#!/usr/bin/env python3
# Installation: Python 3.9+ and `python -m pip install "prompt_toolkit>=3.0.52,<4" "filelock>=3.13,<4"`
# Sync: `python -m pip install "nostr-sdk==0.45.1" "websockets>=12,<18" "keyring>=24,<26"`
# Pictures (optional): `python -m pip install pillow resvg-py`
# Usage: `python practice.py [--web]`

from collections import Counter, defaultdict
from contextlib import contextmanager, suppress
from datetime import datetime, timedelta, timezone
from functools import lru_cache, partial
from copy import deepcopy
from uuid import uuid4
from urllib.parse import unquote_to_bytes
from urllib.request import Request, urlopen
from itertools import count
from types import SimpleNamespace
import asyncio, base64, gzip, html, io, json, os, random, re, shutil, sys, time, webbrowser
from pathlib import Path

if __name__ == "__main__":
  from argparse import ArgumentParser
  parser = ArgumentParser(description="Practice questions in the terminal or browser.")
  parser.add_argument("--web", action="store_true", help="Open the webapp on localhost.")
  if parser.parse_args().web:
    from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
    import webbrowser
    host = "127.0.0.1:8765"
    url = f"http://{host}/index.html"
    class Handler(SimpleHTTPRequestHandler):
      def send_head(self):
        """Serve the web app and nothing else, and only to pages on this address."""
        if self.path.split("?")[0] in ("/", "/index.html") and self.headers.get("Host") == host: return super().send_head()
        self.send_error(404)
    try:
      server = ThreadingHTTPServer(("127.0.0.1", 8765), partial(Handler, directory=str(Path(__file__).resolve().parent)))
    except OSError as error:
      raise SystemExit(f"Cannot serve {url}: {error}") from None
    with server, suppress(KeyboardInterrupt):
      webbrowser.open(url)
      print(f"Serving {url}. Press Ctrl+C to stop.", flush=True)
      server.serve_forever()
    raise SystemExit

try:
  from prompt_toolkit import Application
  from prompt_toolkit.application.current import get_app
  from prompt_toolkit.filters import Condition
  from prompt_toolkit.key_binding import KeyBindings, KeyPress
  from prompt_toolkit.key_binding.bindings.focus import focus_next, focus_previous
  from prompt_toolkit.keys import Keys as InputKeys
  from prompt_toolkit.layout import Dimension, DynamicContainer, HSplit, Layout, ScrollablePane, VSplit, to_container
  from prompt_toolkit.mouse_events import MouseButton, MouseEventType
  from prompt_toolkit.output import ColorDepth
  from prompt_toolkit.styles import Style
  from prompt_toolkit.widgets import Button, Frame, Label, RadioList, TextArea
except ImportError:
  raise SystemExit('Install once: python -m pip install "prompt_toolkit>=3.0.52,<4"') from None

LOCAL_BANK = BANK = Path(__file__).with_name("db.json")
EXCLUDED = (("tag", "Unreliable"), ("tag", "AI"))
HISTORY = (("Wrong", "wrong", True), ("Correct", "correct", True), ("Skipped", "skipped", True), ("Unviewed", "viewed", False))
SETTINGS = ("study", "filters_updated", "resets", "exams")
UI_STATE = Path(__file__).with_name("practice.ui")  # What this device remembers about the screen. It is not part of any deck.
DEFAULT_PROGRESS = {"tracking": {}, "filters": {"included": [], "excluded": list(map(list, EXCLUDED))}, "progress_updated": 0}

def locked(path=None):
  from filelock import FileLock
  return FileLock((path or BANK).with_suffix(".lock"), timeout=10)

def question_pictures(q):
  return [image for image in [q.get("image"), *(q["choiceImages"] if isinstance(q.get("choiceImages"), list) else [])] if isinstance(image, dict)] if isinstance(q, dict) else []
def pack_pictures(data):
  """A file stores each picture once under "pictures", and questions point at it with "#key"."""
  keys = {}
  ref = lambda image: image and {**image, "src": "#" + str(keys.setdefault(image["src"], len(keys)))}
  questions = [{**q, **({"image": ref(q["image"])} if q.get("image") else {}), **({"choiceImages": list(map(ref, q["choiceImages"]))} if q.get("choiceImages") else {})} for q in data["questions"]]
  return {**data, "pictures": {str(key): src for src, key in keys.items()}, "questions": questions}
def unpack_pictures(raw):
  pictures = raw.pop("pictures", None) if isinstance(raw, dict) else None
  if isinstance(pictures, dict) and isinstance(raw.get("questions"), list):
    for image in (image for q in raw["questions"] for image in question_pictures(q)):
      if isinstance(image.get("src"), str) and image["src"][:1] == "#": image["src"] = pictures.get(image["src"][1:], image["src"])
  return raw

def write_database(path, data):
  """Swap in the new database file in one step. The caller holds the lock."""
  temporary = path.with_suffix(".tmp")
  with temporary.open("w", encoding="utf-8") as file:
    file.write(json.dumps(pack_pictures(data), ensure_ascii=False, indent=2) + "\n")
    file.flush()
    os.fsync(file.fileno())
  temporary.replace(path)

def read_ui():
  with suppress(OSError, ValueError):
    state = json.loads(UI_STATE.read_text(encoding="utf-8"))
    if isinstance(state, dict): return state
  return {}
def filters_open(): return read_ui().get("filters_open") is not False
def save_ui(**changes):
  with suppress(OSError): UI_STATE.write_text(json.dumps({**read_ui(), **changes}) + "\n", encoding="utf-8")

def require(valid, message):
  if not valid: raise ValueError(message)
def clock(): return int(time.time() * 1000)
def now(): return datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
def read_time(text): return datetime.fromisoformat(text.replace("Z", "+00:00")).timestamp() * 1000
def valid_time(text):
  with suppress(ValueError, TypeError, AttributeError, OverflowError): return read_time(text) is not None
  return False
def nonblank(value): return isinstance(value, str) and bool(value.strip())
def list_of(value, valid): return isinstance(value, list) and all(map(valid, value))
def hex32(value): return isinstance(value, str) and len(value) == 32 and all(c in "0123456789abcdef" for c in value)
def valid_stamp(row):
  return isinstance(row, dict) and type(row.get("updated")) is int and 0 <= row["updated"] <= 9007199254740991 and hex32(row.get("writer")) and hex32(row.get("address"))
def valid_filters(filters):
  return isinstance(filters, dict) and all(list_of(filters.get(key), lambda pair:
    isinstance(pair, list) and len(pair) == 2 and pair[0] in ("tag", "source", "history") and nonblank(pair[1]))
    for key in ("included", "excluded"))

class Store(dict):
  def __init__(self, raw=None, revision=None):
    # `revision` says which questions and metadata have been checked already.
    if raw is None:
      with locked():
        raw = json.loads(BANK.read_text(encoding="utf-8-sig"))
    super().__init__(deepcopy(DEFAULT_PROGRESS) | unpack_pictures(raw))
    metadata = self.setdefault("metadata", {})
    require(isinstance(self.get("questions"), list) and isinstance(metadata, dict) and all(isinstance(q, dict) and isinstance(q.get("id"), str) for q in self.questions), "Invalid questions.")
    self.revision = json.dumps([self.questions, metadata])
    if self.revision != revision:
      for q in self.questions: validate(q, allow_blank_tags=True)
      require(len({q["id"] for q in self.questions}) == len(self.questions), "Question IDs must be unique.")
      require(isinstance(metadata.get("tag_definitions", {}), dict) and all(isinstance(text, (str, type(None))) for text in metadata.get("tag_definitions", {}).values()), "Invalid tag definitions.")
    validate_snapshot(dict(self, updated=self["progress_updated"]))
    versions = metadata.get("sync_edits", {})
    require(isinstance(versions, dict) and set(versions) <= {"questions", "tags"} and all(isinstance(rows, dict) for rows in versions.values()), "Invalid local edit versions.")
    require(all(isinstance(key, str) and key and valid_stamp(row) and set(row) == {"updated", "writer", "address"} for rows in versions.values() for key, row in rows.items()), "Invalid local edit version.")

  @property
  def questions(self): return self["questions"]
  @property
  def definitions(self): return {key: value for key, value in self.get("metadata", {}).get("tag_definitions", {}).items() if value is not None}
  @property
  def records(self):
    metadata = self["metadata"]
    versions = metadata.get("sync_edits", {})
    values = (("question", {q["id"]: q for q in self.questions}, versions.get("questions", {})), ("tag", metadata.get("tag_definitions", {}), versions.get("tags", {})))
    return {(kind, key): {"value": rows.get(key), **stamps.get(key, {})} for kind, rows, stamps in values for key in rows | stamps}

  def change(self, changes=None, imported=False, progress=False):
    # True means progress changed here. A dict is progress that was downloaded.
    with locked():
      current = Store(json.loads(BANK.read_text(encoding="utf-8-sig")), self.revision)
      require(changes is None or current.revision == self.revision, "Database changed elsewhere. Reopen the editor before saving.")
      raw = deepcopy({key: value for key, value in self.items() if key not in ("questions", "metadata")}) | {key: current[key] for key in ("questions", "metadata")} if changes is None else dict(current)
      metadata = raw["metadata"]
      if changes is not None:
        rows = {"question": {q["id"]: q for q in raw["questions"]}, "tag": metadata.setdefault("tag_definitions", {})}
        metadata["sync_edits"] = versions = {"questions": {}, "tags": {}, **metadata.get("sync_edits", {})}
        writers = defaultdict(lambda: uuid4().hex)
        for (kind, key), value in changes.items():
          previous = versions[kind + "s"].get(key, {})
          stamp = {field: value[field] for field in ("updated", "writer", "address")} if imported else {"updated": max(clock(), previous.get("updated", 0) + 1), "writer": writers[kind], "address": previous.get("address") or uuid4().hex}
          value = deepcopy(value["value"] if imported else value)
          validate_snapshot({"type": kind, "key": key, "value": value, **stamp}, editing=True)
          if value is None: rows[kind].pop(key, None)
          else: rows[kind][key] = value
          versions[kind + "s"][key] = stamp
        raw["questions"] = list(rows["question"].values())
      if progress is True and current["progress_updated"] > self["progress_updated"]: raw.update(merge_progress(progress_of(self), progress_of(current)))
      if isinstance(progress, dict): validate_snapshot(progress)
      if isinstance(progress, dict) or progress is False and changes is None and current["progress_updated"] > self["progress_updated"]:
        source = dict(progress, progress_updated=progress["updated"]) if isinstance(progress, dict) and progress["updated"] >= current["progress_updated"] else current
        raw.update({key: deepcopy(source[key]) for key in (*DEFAULT_PROGRESS, *SETTINGS) if source.get(key) is not None})
      removed = metadata.get("sync_edits", {}).get("questions", {}).keys() - {q["id"] for q in raw["questions"]}
      previous = max(snapshot["progress_updated"] for snapshot in (raw, self, current))
      raw["progress_updated"] = max(clock(), previous + 1) if progress is True or raw["tracking"].keys() & removed else previous
      for key in removed: raw["tracking"].pop(key, None)
      updated = Store(raw, current.revision)
      write_database(BANK, updated)
      self.clear()
      self.update(updated)
      self.revision = updated.revision

def rank(row): return row.get("updated", 0), row.get("writer", ""), -int(row["address"], 16) if hex32(row.get("address")) else -2 ** 128
def validate_snapshot(row, editing=False):
  if editing:
    kind, key, value = (row.get(field) for field in ("type", "key", "value"))
    require(kind in ("question", "tag") and isinstance(key, str) and key and valid_stamp(row) and "value" in row, "Invalid edit snapshot.")
    if kind == "question" and value is not None:
      require(isinstance(value, dict) and value.get("id") == key, "Invalid question edit.")
      validate(value, allow_blank_tags=True)
    elif kind == "tag": require(value is None or isinstance(value, str), "Invalid tag edit.")
  else:
    require(type(row.get("updated")) is int and row["updated"] >= 0 and isinstance(row.get("tracking"), dict), "Invalid progress snapshot.")
    require(valid_filters(row.get("filters")), "Invalid progress filters.")
    require(all(isinstance(qid, str) and isinstance(track, dict)
      and (track.get("viewed") is None or isinstance(track["viewed"], str))
      and list_of(track.get("wrong", []), lambda item: isinstance(item, dict) and all(isinstance(item.get(key), str) for key in ("at", "answer")))
      and list_of(track.get("correct", []), lambda item: isinstance(item, dict) and isinstance(item.get("at"), str))
      and list_of(track.get("skipped", []), lambda item: isinstance(item, str))
      for qid, track in row["tracking"].items()), "Invalid progress tracking.")

def read_resets(value):
  return {field: list(row) for field, row in (value if isinstance(value, dict) else {}).items()
    if field in ("wrong", "correct", "skipped", "viewed", "exams") and list_of(row, lambda at: type(at) is int and at >= 0) and len(row) == 2}

def read_scores(value):
  """Keep the mock exam scores that are valid, oldest first."""
  numbers = (("total", 1, 500), ("right", 0, 500), ("pass", 1, 100), ("seconds", 0, 9007199254740991))
  rows = [row for row in (value if isinstance(value, list) else []) if isinstance(row, dict) and valid_time(row.get("at"))
    and all(type(row.get(key)) is int and low <= row[key] <= high for key, low, high in numbers) and row["right"] <= row["total"]]
  return [row for _, row in sorted({row["at"]: row for row in rows}.items())]

def progress_of(data):
  included, excluded = load_filters(data)
  return {"updated": data["progress_updated"], "tracking": data["tracking"], "filters": {"included": sorted(map(list, included)), "excluded": sorted(map(list, excluded))}, **{key: data[key] for key in SETTINGS if data.get(key)}}

def merge_progress(own, remote):
  """Pool the answers of two snapshots. Filters and schedule settings come from whichever changed them last."""
  resets = read_resets(own.get("resets"))
  for field, row in read_resets(remote.get("resets")).items():
    if field not in resets or row[0] > resets[field][0]: resets[field] = row
  def kept(field, at):
    try: return field not in resets or read_time(at) > resets[field][1]
    except ValueError: return True
  tracking = {}
  for key in own["tracking"] | remote["tracking"]:
    a, b = own["tracking"].get(key, {}), remote["tracking"].get(key, {})
    events = {field: [event for event in (a.get(field) or []) + (b.get(field) or []) if kept(field, event if field == "skipped" else event["at"])] for field in ("wrong", "correct", "skipped")}
    rights = {}
    for event in events["correct"]:
      if not rights.get(event["at"], {}).get("guess"): rights[event["at"]] = event
    fields = {
      "viewed": min((at for at in (a.get("viewed"), b.get("viewed")) if at and kept("viewed", at)), default=None),
      "wrong": [event for _, event in sorted({(event["at"], event["answer"]): event for event in events["wrong"]}.items())],
      "correct": [event for _, event in sorted(rights.items())],
      "skipped": sorted(set(events["skipped"]))}
    row = {field: value for field, value in {**b, **a, **fields}.items() if value}
    if row: tracking[key] = row
  def pick(a, b): return own if a > b or a == b and own["updated"] > remote["updated"] else remote
  filters = pick(own.get("filters_updated") or 0, remote.get("filters_updated") or 0)
  a, b = own.get("study"), remote.get("study")
  a, b = (study if isinstance(study, dict) else None for study in (a, b))
  study = a if not b else b if not a else pick(a.get("updated") or 0, b.get("updated") or 0)["study"]
  merged = {"tracking": tracking, "filters": filters["filters"], "filters_updated": filters.get("filters_updated") or 0, "resets": resets,
    "exams": [row for row in read_scores(read_scores(remote.get("exams")) + read_scores(own.get("exams"))) if kept("exams", row["at"])]}
  return {**merged, "study": study} if study else merged

def progress_key(progress):
  filters = {key: sorted(map(list, progress["filters"][key])) for key in ("included", "excluded")}
  plain = {"updated": 0, **progress, "resets": {}}  # Merging with nothing sorts the answers and drops repeats, same as the web app.
  return [merge_progress(plain, {**plain, "tracking": {}})["tracking"], filters, progress.get("filters_updated") or 0, progress.get("study") or None, read_resets(progress.get("resets")), read_scores(progress.get("exams"))]

def sync_decks(data, newest, decode, pieces, pack, post):
  """Share the deck list both ways. Decks we don't have become files, and this deck's questions upload once, in parts."""
  read = lambda address: decode(event) if (event := newest(address)) else None
  listed, files, notes = (read("practice-decks") or {}).get("decks"), deck_files(), []
  listed = listed if isinstance(listed, dict) else {}
  for identity, deck in listed.items():
    if not hex32(identity) or not isinstance(deck, dict) or deck.get("deleted") or identity in files.values(): continue
    manifest = read(bank := f"practice-bank-{identity}") or {"metadata": {}, "parts": 0}
    require(isinstance(manifest.get("metadata"), dict) and type(manifest.get("parts")) is int and 0 <= manifest["parts"] <= 2000, "Invalid deck questions.")
    parts = pieces(bank + "-", manifest["parts"])
    require(all(part.get("base") == manifest.get("base") and isinstance(part.get("questions"), list) for part in parts), "Deck questions are incomplete. Sync the other device again.")
    title = deck_name(deck.get("name")) or identity
    path = next(path for n in count(1) if not (path := files_folder() / f"{title}{f' {n}' if n > 1 else ''}.json").exists())
    base = {"base": manifest["base"]} if hex32(manifest.get("base")) else {}
    write_database(path, Store({"metadata": {"title": title, **manifest["metadata"], "deck": identity, **base}, "questions": [q for part in parts for q in part["questions"]]}))
    notes.append("Added " + path.stem)
  own = {identity: {"name": path.stem, "updated": clock()} for path, identity in files.items() if hex32(identity) and identity not in listed}
  if own:
    post("practice-decks", {"decks": {**listed, **own}}, newest("practice-decks"))
    notes += ["Shared " + deck["name"] for deck in own.values()]
  metadata = {key: value for key, value in data["metadata"].items() if key != "sync_edits"}
  stamped = data["metadata"].get("sync_edits", {}).get("questions", {})
  if hex32(metadata.get("deck")) and any(q["id"] not in stamped for q in data.questions) and not newest(bank := "practice-bank-" + metadata["deck"]):
    base, parts, used = metadata.get("base") if hex32(metadata.get("base")) else uuid4().hex, [[]], 0
    for q, size in ((q, len(pack(q))) for q in data.questions):
      if used and used + size > 60000: parts, used = parts + [[]], 0
      parts[-1].append(q)
      used += size
    for i, questions in enumerate(parts): post(f"{bank}-{i}", {"base": base, "questions": questions}, newest(f"{bank}-{i}"))
    post(bank, {"base": base, "parts": len(parts), "metadata": metadata}, None)
    notes.append(f"Uploaded {plural(len(data.questions), 'question')}")
  return ". ".join(notes)

@contextmanager
def relay():
  """Open the saved relay with the saved account."""
  import keyring
  from nostr_sdk import Keys
  from websockets.sync.client import connect
  url, secret = (keyring.get_password("practice", key) for key in ("relay", "nostr"))
  require(url and secret, "Open Settings and save a relay and Nostr account first.")
  url = os.environ.get("NOSTR_RELAY") or url
  require(url.startswith("wss://"), "Use a wss:// NOSTR_RELAY.")
  with connect(url, open_timeout=8, close_timeout=2, max_size=4 * 1024 * 1024) as socket: yield url, Keys.parse(secret), socket

def sync_all(data):
  with relay() as link: return ". ".join(filter(None, (sync(data, True, link=link), sync(data, link=link), sync(data, decks=True, link=link)))) + "."

def sync(data, editing=False, decks=False, link=None):
  """Swap edits, progress or decks with the relay. With no link given, open one just for this call."""
  if link is None:
    with relay() as link: return sync(data, editing, decks, link)
  from nostr_sdk import Event, EventBuilder, Kind, Tag, Timestamp
  url, keys, socket = link
  public_key = keys.public_key()
  pubkey = public_key.to_hex()
  if editing:
    with urlopen(Request("https://" + url[6:], headers={"Accept": "application/nostr+json"}), timeout=8) as response:
      limit = json.load(response).get("limitation", {}).get("max_limit")
    require(type(limit) is int and limit >= 2, "Relay does not advertise a safe query limit in NIP-11.")
    limit = min(500, limit)
  if not editing and not decks: data.change()
  deck = data["metadata"].get("deck")
  name = "practice-decks" if decks else ("practice-edit" if editing else "practice-progress") + (f"-{deck}" if hex32(deck) else "")
  prefix = name + ":"
  tag = ["t" if editing else "d", name]
  def exchange(message, finish, expect=None):
    identity = message[1]["id"] if finish == "OK" else message[1]
    socket.send(json.dumps(message))
    while True:
      packet = json.loads(socket.recv(timeout=8))
      if packet[1:2] != [identity]: continue
      if packet[0] == "CLOSED" and finish == "EOSE": raise ValueError(packet[2] or "Relay closed subscription.")
      if packet[0] == finish:
        if finish == "OK" and not packet[2]: raise ValueError(packet[3] or "Relay rejected event.")
        if finish == "EOSE": socket.send(json.dumps(["CLOSE", identity]))
        return
      if packet[0] == "EVENT" and finish == "EOSE":
        event = packet[2]
        require(Event.from_json(json.dumps(event)).verify() and event.get("pubkey") == pubkey and event.get("kind") == 30078 and (expect or tag) in event.get("tags", []), "Invalid relay event.")
        yield event
  def query(**bounds): return list(exchange(["REQ", uuid4().hex, {"authors": [pubkey], "kinds": [30078], "#" + tag[0]: [name], **bounds}], "EOSE"))
  pack = lambda row: base64.b64encode(gzip.compress(json.dumps(row, ensure_ascii=False, separators=(",", ":")).encode())).decode()
  unpack = lambda text: json.loads(gzip.decompress(base64.b64decode(text, validate=True)))
  decode = lambda event: unpack(keys.nip44_decrypt(public_key, event["content"]))
  def newest(address):
    found = exchange(["REQ", uuid4().hex, {"authors": [pubkey], "kinds": [30078], "#d": [address], "limit": 1}], "EOSE", ["d", address])
    return min(found, key=lambda event: (-event["created_at"], event["id"]), default=None)
  pieces = lambda address, total: [decode(event) if (event := newest(address + str(i))) else {} for i in range(total)]
  counts, published = Counter(), 0
  def post(address, row, prior):
    text = pack(row)
    require(len(text) <= 65535, ("An edit" if editing else "Progress") + " is too large for a Nostr event.")
    created = max(int(time.time()), prior["created_at"] + 1 if prior else 0)
    require(created - time.time() <= 2, f"Relay {'edit' if editing else 'progress'} has a future timestamp. Check device clocks.")
    while editing and counts[created] >= min(400, limit - 1): created += 1
    time.sleep(max(0, created - time.time()))
    tags = [["d", address]] + ([["t", name]] if editing else [])
    event = json.loads(EventBuilder(Kind(30078), keys.nip44_encrypt(public_key, text)).tags(list(map(Tag.parse, tags))).custom_created_at(Timestamp.from_secs(created)).finalize(keys).as_json())
    list(exchange(["EVENT", event], "OK"))
    counts[created] += 1
    if prior: counts[prior["created_at"]] -= 1
  if decks: return sync_decks(data, newest, decode, pieces, pack, post)
  events, bounds = {}, {"limit": limit} if editing else {}
  while page := query(**bounds):
    events.update((event["id"], event) for event in page)
    if not editing or len(page) < limit: break
    oldest = min(event["created_at"] for event in page)
    require(oldest < bounds.get("until", float("inf")), "Too many edits in one second to read safely from the relay.")
    bounds["until"] = oldest
  latest, remote = {}, {}
  for event in sorted(events.values(), key=lambda event: (-event["created_at"], event["id"])):
    addresses = [tag[1] for tag in event["tags"] if len(tag) == 2 and tag[0] == "d" and tag[1].startswith(prefix) and hex32(tag[1][len(prefix):])] if editing else [name]
    if len(addresses) == 1 and (address := addresses[0]) not in latest:
      row = decode(event)
      if not editing and type(row.get("parts")) is int:
        # Big progress comes in parts, and each part says which upload it belongs to.
        parts = pieces(name + ":", row["parts"]) if 1 <= row["parts"] <= 1000 else [{}]
        if not all(part.get("id") == row.get("id") and isinstance(part.get("data"), str) for part in parts):
          # This upload stopped halfway. Every device still has its own answers, so ours can replace it.
          latest[address] = event, {}
          continue
        row = unpack("".join(part["data"] for part in parts))
      validate_snapshot(row, editing)
      require(not editing or address == prefix + row["address"], "Invalid edit address.")
      key = (row["type"], row["key"]) if editing else ("progress", "")
      latest[address] = event, row
      remote[key] = max(remote.get(key, row), row, key=rank)
  if editing:
    records = data.records
    data.change({key: row for key, row in remote.items() if rank(row) > rank(records.get(key, {}))}, imported=True)
    local = ({"type": kind, "key": key, **row} for (kind, key), row in data.records.items() if "updated" in row and rank(row) > rank(latest.get(prefix + row["address"], (None, {}))[1]))
  else:
    own = progress_of(data)
    received = False
    if progress := remote.get(("progress", "")):
      merged = merge_progress(own, progress)
      for key in data["metadata"].get("sync_edits", {}).get("questions", {}).keys() - {q["id"] for q in data.questions}: merged["tracking"].pop(key, None)
      send, received = progress_key(merged) != progress_key(progress), progress_key(merged) != progress_key(own)
      merged["updated"] = max(clock(), own["updated"], progress["updated"] + 1) if send else max(own["updated"], progress["updated"])
      data.change(progress=merged)
      require(data["progress_updated"] == merged["updated"], "Progress changed during sync. Sync again.")
      if not send: return "Received" if received else "Up to date"
      own = merged
    local = [own]
  counts.update(event["created_at"] for event in events.values())
  for published, row in enumerate(local, 1):
    address, text = prefix + row["address"] if editing else name, pack(row)
    if not editing and len(text) > 60000:
      identity, chunks = uuid4().hex, [text[i:i + 48000] for i in range(0, len(text), 48000)]
      for i, chunk in enumerate(chunks): post(f"{name}:{i}", {"id": identity, "data": chunk}, newest(f"{name}:{i}"))
      row = {"updated": row["updated"], "id": identity, "parts": len(chunks)}
    post(address, row, latest.get(address, (None, None))[0])
  return (f"Sent {plural(published, 'edit')}" if published else "") if editing else "Combined" if received else "Sent"

STYLE = Style.from_dict({'frame.border': '#767676', 'frame.label': 'bold', 'btn': 'bg:#39424f #ffffff', 'primary': 'bg:#0a4fc4 #ffffff bold', 'focus': 'bg:#ffcd00 #000000 bold', 'included': 'bg:#0b6b31 #ffffff', 'excluded': 'bg:#ab1d15 #ffffff', 'radio-selected': 'bg:#ffcd00 #000000 bold', 'muted': '#767676', 'field': 'bg:#dfe6f2 #000000'})

# Study rules, the same as the web app's. Dates are in milliseconds. A setting is [label, name, lowest, highest] or [label, name, kind].
STUDY = {'feedback': True, 'exam': '', 'newPerDay': 10, 'maxReviews': 30, 'wrong': {'gap': 5, 'after': '1d'}, 'guess': {'gap': 0, 'after': '1d'}, 'right': ['1d', '3d', '7d', '14d'], 'rightGap': 0,
  'mock': {'count': 50, 'pass': 80, 'minutes': 0}, 'readyDays': 3, 'boss': {'size': 10, 'misses': 1, 'hits': 2, 'window': '1d'}, 'streak': {'answers': 10, 'misses': 1, 'per': 'week'}}
RULES = [('exam date (YYYY-MM-DD, or blank)', 'exam', 'date'), ('new questions a day', 'newPerDay', 0, 500), ('most reviews a session', 'maxReviews', 1, 500),
  ('wrong: again after this many questions (0 = not today)', 'wrong.gap', 0, 100), ('wrong: then after', 'wrong.after', 'wait'),
  ('lucky guess: again after this many questions', 'guess.gap', 0, 100), ('lucky guess: then after', 'guess.after', 'wait'), ('right: again after this many questions (0 = not today)', 'rightGap', 0, 100), ('right: then after, in a row', 'right', 'waits'),
  ('mock exam: questions', 'mock.count', 1, 500), ('mock exam: pass mark (%)', 'mock.pass', 1, 100), ('mock exam: minutes (0 = no limit)', 'mock.minutes', 0, 600),
  ('ready after right answers on this many days', 'readyDays', 1, 30), ('boss round: most bosses', 'boss.size', 1, 100), ('boss: misses to become one', 'boss.misses', 1, 20),
  ('boss: right answers to defeat', 'boss.hits', 1, 10), ('boss: one hit counts every', 'boss.window', 'wait'),
  ('streak: answers that make a day count', 'streak.answers', 1, 500), ('streak: free misses', 'streak.misses', 0, 20), ('streak: free misses every (week or month)', 'streak.per', 'period')]
MINUTE, DAY = 60_000, 86_400_000

def parse_wait(text):
  """Return (calendar days, 0) or (0, milliseconds), or None when the text is not a wait."""
  match = isinstance(text, str) and re.fullmatch(r'\s*(\d{1,4}(?:\.\d+)?)\s*(m|mins?|minutes?|h|hrs?|hours?|d|days?|w|weeks?)\s*', text, re.I | re.A)
  if not match or not float(match[1]): return None
  unit, amount = match[2][0].lower(), float(match[1])
  if unit in 'mh': return 0, amount * MINUTE * (60 if unit == 'h' else 1)
  amount *= 7 if unit == 'w' else 1
  return (int(amount), 0) if amount.is_integer() else (0, amount * DAY)

def exam_time(text): return int(datetime.strptime(text, '%Y-%m-%d').timestamp() * 1000)

def fits(rule, value):
  if len(rule) == 4: return type(value) is int and rule[2] <= value <= rule[3]
  if rule[2] == 'date':
    with suppress(ValueError, TypeError, OverflowError): return value == '' or bool(re.fullmatch(r'\d{4}-\d\d-\d\d', value) and exam_time(value))
    return False
  if rule[2] == 'waits': return isinstance(value, list) and bool(value) and all(map(parse_wait, value))
  return value in ('week', 'month') if rule[2] == 'period' else bool(parse_wait(value))

def setting(source, path, value=None):
  *parents, last = path.split('.')
  for key in parents: source = source.get(key) if isinstance(source, dict) else None
  if value is not None: source[last] = value
  return source.get(last) if isinstance(source, dict) else None

def read_study(data):
  result, saved = deepcopy(STUDY), data.get('study')
  if isinstance(saved, dict):
    if type(saved.get('feedback')) is bool: result['feedback'] = saved['feedback']
    for rule in RULES:
      if fits(rule, value := setting(saved, rule[1])): setting(result, rule[1], deepcopy(value))
  return result

def save_study(data, study):
  data['study'] = {**study, 'updated': clock()}
  data.change(progress=True)

def add_days(at, days): return int(datetime.combine(datetime.fromtimestamp(at / 1000).date() + timedelta(days), datetime.min.time()).timestamp() * 1000)
def after(at, wait):
  days, rest = parse_wait(wait)
  return add_days(at, days) if days else at + rest

def attempts(row):
  """List (time, result, answer), oldest first. The result is wrong, right, or guess."""
  events = []
  for event in (row or {}).get('wrong', []) + (row or {}).get('correct', []):
    with suppress(ValueError):
      events.append((read_time(event['at']), 'wrong' if 'answer' in event else 'guess' if event.get('guess') else 'right', event.get('answer')))
  return sorted(events, key=lambda event: event[0])

def due_after(study, key, at, wait):
  due = after(at, wait)
  if not study['exam']: return due
  exam, spread = exam_time(study['exam']), 7
  if due < exam or at >= add_days(exam, -3): return due
  units = key.encode('utf-16-le')
  for low, high in zip(units[::2], units[1::2]): spread = (spread * 31 + low + 256 * high) & 0xffffffff
  return add_days(exam, -1 - spread % 3)

def schedule(study, key, row):
  """Walk through the answers again. Return (first answer, next review), or None for a new question."""
  events, step, due = attempts(row), 0, float('-inf')
  for at, result, _ in events:
    if result != 'right': step, due = 0, due_after(study, key, at, study[result]['after'])
    elif at >= due: step, due = step + 1, due_after(study, key, at, study['right'][min(step + 1, len(study['right'])) - 1])
  return (events[0][0], due) if events else None

def study_pool(data):
  """Scored questions that match the filters. The history filters only count for Practice all."""
  included, excluded = ({pair for pair in pairs if pair[0] != 'history'} for pairs in load_filters(data))
  return [q for q in pool(data.questions, included, excluded, data['tracking']) if q['answer'] is not None]

def today_plan(data, study):
  """Return (due questions, new questions, how many new ones to use, next review time)."""
  current, tracking = clock(), data['tracking']
  plans = {key: plan for key, row in tracking.items() if (plan := schedule(study, key, row))}
  started = sum(first >= add_days(current, 0) for first, _ in plans.values())
  questions = study_pool(data)
  due = sorted((q for q in questions if q['id'] in plans and plans[q['id']][1] <= current), key=lambda q: plans[q['id']][1])
  fresh = [q for q in questions if q['id'] not in plans]
  count = min(len(fresh), max(0, study['newPerDay'] - started))
  if not due and not count: count = min(len(fresh), study['newPerDay'] or STUDY['newPerDay'])
  return due, fresh, count, min((plans[q['id']][1] for q in questions if q['id'] in plans and plans[q['id']][1] > current), default=None)

def right_days(row):
  days = set()
  for at, result, _ in attempts(row): days = days | {add_days(at, 0)} if result == 'right' else set()
  return len(days)

def boss_state(study, row):
  """Return (misses, hits, time of the next possible hit)."""
  misses, hits, ready = 0, 0, float('-inf')
  for at, result, _ in attempts(row):
    misses += result == 'wrong'
    if result != 'right': hits, ready = 0, float('-inf')
    elif at >= ready: hits, ready = hits + 1, after(at, study['boss']['window'])
  return misses, hits, ready

def boss_plan(data, study):
  """Return (bosses that can be hit now, defeated count, next possible hit)."""
  states = [(q, *boss_state(study, data['tracking'].get(q['id']))) for q in study_pool(data) if data['tracking'].get(q['id'], {}).get('wrong')]
  bosses = [state for state in states if state[1] >= study['boss']['misses']]
  alive = [state for state in bosses if state[2] < study['boss']['hits']]
  ready = sorted((state for state in alive if state[3] <= clock()), key=lambda state: (-state[1], state[2]))
  return [state[0] for state in ready], len(bosses) - len(alive), min((state[3] for state in alive if state[3] > clock()), default=None)

def streak_info(data, study):
  """Return (current streak, best streak, answers today, free misses left, last seven days)."""
  rule, today = study['streak'], add_days(clock(), 0)
  answers = Counter(add_days(at, 0) for row in data['tracking'].values() for at, _, _ in attempts(row))
  def period(day):
    date = datetime.fromtimestamp(day / 1000).date()
    return (date.year, date.month) if rule['per'] == 'month' else date - timedelta(date.weekday())
  done, free, used = {day for day, count in answers.items() if count >= rule['answers']}, set(), Counter()
  day, current, best = min(done, default=today + 1), 0, 0
  while day <= today:
    if day in done: current, best = current + 1, max(best, current + 1)
    elif day < today and current:
      used[period(day)] += 1
      if used[period(day)] > rule['misses']: current, used = 0, Counter()
      else: free.add(day)
    day = add_days(day, 1)
  week = ''.join('■' if day in done else '○' if day in free else '·' for day in (add_days(today, i) for i in range(-6, 1)))
  return current, best, answers[today], max(0, rule['misses'] - used[period(today)]), week

def plural(count, word): return f"{count} {word}{'' if count == 1 else 'es' if word.endswith('s') else 's'}"
def when(at):
  if at is None: return 'later'
  days = round((add_days(at, 0) - add_days(clock(), 0)) / DAY)
  return 'now' if at <= clock() else 'today at ' + datetime.fromtimestamp(at / 1000).strftime('%H:%M') if days == 0 else 'tomorrow' if days == 1 else f'in {days} days'
def bar(part, total, width=20): return '█' * (filled := round(width * part / total) if total else 0) + '░' * (width - filled)
def passed(score): return score['right'] * 100 >= score['total'] * score['pass']

def mix_topics(questions):
  groups, result = defaultdict(list), []
  for q in random.sample(questions, len(questions)): groups[(q.get('topic') or '').lower()].append(q)
  while len(result) < len(questions):
    last = (result[-1].get('topic') or '').lower() if result else None
    topic = max((key for key in groups if groups[key]), key=lambda key: (key != last, len(groups[key])))
    result.append(groups[topic].pop())
  return result

# Pictures are drawn with colored half blocks. That needs Pillow, plus resvg-py for SVG files.
PICTURES = {'.svg': 'svg+xml', '.png': 'png', '.jpg': 'jpeg', '.jpeg': 'jpeg', '.webp': 'webp', '.gif': 'gif'}
def picture_bytes(src):
  head, _, body = src.partition(',')
  return base64.b64decode(body) if head.endswith(';base64') else unquote_to_bytes(body)

@lru_cache(64)
def picture_text(src, columns, lines):
  """Return prompt_toolkit fragments for a picture, or None if it can't be drawn."""
  try:
    from PIL import Image
    content = picture_bytes(src)
    if src.startswith('data:image/svg'):
      import resvg_py
      content = bytes(resvg_py.svg_to_bytes(svg_string=content.decode(), width=400))
    image = Image.open(io.BytesIO(content)).convert('RGBA')
  except Exception: return None
  image.thumbnail((columns, lines * 2), Image.LANCZOS)
  color = lambda x, y: '#%02x%02x%02x' % pixel[:3] if y < image.height and (pixel := image.getpixel((x, y)))[3] > 127 else ''
  text = []
  for y in range(0, image.height, 2):
    for x in range(image.width):
      top, bottom = color(x, y), color(x, y + 1)
      text.append((f'fg:{top} bg:{bottom}', '▀') if top and bottom else ('fg:' + top, '▀') if top else ('fg:' + bottom, '▄') if bottom else ('', ' '))
    text.append(('', '\n'))
  return text[:-1]

def open_page(title, content):
  """Show some HTML in the browser."""
  import tempfile
  with tempfile.NamedTemporaryFile('w', suffix='.html', delete=False, encoding='utf-8') as file:
    file.write(f'<!doctype html><meta charset="utf-8"><title>{title}</title>{content}')
  webbrowser.open(Path(file.name).as_uri())

def open_picture(src):
  open_page('Picture', f'<body style="margin:0;display:grid;place-items:center;min-height:100vh;background:#fff"><img src="{html.escape(src, quote=True)}" style="max-width:96vw;max-height:96vh">')

def open_link(url):
  # Windows drops "#page=" from a file link it is given directly, so a small page passes it on.
  if url.startswith('file:'): open_page('Manual', f'<meta http-equiv="refresh" content="0;url={html.escape(url, quote=True)}">')
  else: webbrowser.open(url)

def typed_path(text): return Path(str(text).strip().strip('\'"')).expanduser()

def load_picture(path):
  """Read a picture file as text small enough to travel inside one synced question."""
  path = typed_path(path)
  kind = PICTURES.get(path.suffix.lower())
  require(kind, 'Use an SVG, PNG, JPEG, WebP or GIF picture.')
  content, limit = path.read_bytes(), 45000
  encode = lambda kind, content: f'data:image/{kind};base64,' + base64.b64encode(content).decode()
  if len(src := encode(kind, content)) <= limit: return src
  require(kind != 'svg+xml', 'This SVG file is too large to store.')
  try: from PIL import Image, ImageOps
  except ImportError: raise ValueError('Large pictures need Pillow: python -m pip install pillow') from None
  image = ImageOps.exif_transpose(Image.open(io.BytesIO(content))).convert('RGBA')
  image = Image.alpha_composite(Image.new('RGBA', image.size, 'white'), image).convert('RGB')
  for size in (800, 640, 512, 400, 300, 200):
    image.thumbnail((size, size))
    for quality in (85, 70, 50):
      image.save(output := io.BytesIO(), 'JPEG', quality=quality)
      if len(src := encode('jpeg', output.getvalue())) <= limit: return src
  raise ValueError('This picture is too detailed to store.')

def add_pictures(data, folder):
  """Attach every picture in a folder whose file name is a question ID."""
  folder = typed_path(folder)
  require(folder.is_dir(), 'Choose a folder.')
  ids, changes = {q['id'].lower(): q for q in data.questions}, {}
  for path in sorted(folder.iterdir()):
    if path.suffix.lower() in PICTURES and (q := ids.get(path.stem.lower())):
      changes['question', q['id']] = {**q, 'image': {**(q.get('image') or {}), 'src': load_picture(path)}}
  require(changes, 'No picture name matches a question ID.')
  data.change(changes)
  return f"Added {plural(len(changes), 'picture')}."

def submit(value=None, event=None):
  if isinstance(value, InputKeys): get_app().key_processor.feed(KeyPress(value))
  elif value is KeyboardInterrupt: get_app().exit(exception=KeyboardInterrupt())
  else: get_app().exit(result=value() if callable(value) else value)

def button(text, value, style='', enabled=True):
  widget = Button(text, handler=partial(submit, value) if enabled else None, width=max(5, len(text) + 2))
  widget.window.style = lambda: 'class:muted' if not enabled else 'class:focus' if get_app().layout.has_focus(widget) else style or 'class:btn'
  widget.control.focusable = Condition(lambda: enabled)
  return widget

def row(*items):
  items = [button(*item) if isinstance(item, tuple) else item for item in items]
  width = sum(to_container(item).preferred_width(1000).preferred or 0 for item in items) + len(items) - 1
  return DynamicContainer(lambda: VSplit(items, padding=1) if get_app().output.get_size().columns >= width + 4 else HSplit(items))

def view(title, body, actions=(), keys=None, focus=None, header=(), work=None, deadline=None):
  bindings = KeyBindings()
  in_text = Condition(lambda: getattr(get_app().layout.current_control, 'buffer', None) is not None and get_app().layout.current_control.buffer.multiline())
  for key, handler in [('tab', focus_next), ('s-tab', focus_previous)]: bindings.add(key)(handler)
  for key, handler in [('down', focus_next), ('up', focus_previous)]: bindings.add(key, filter=~in_text)(handler)
  for key, value in {'escape': None, 'c-c': KeyboardInterrupt, '<sigint>': KeyboardInterrupt, **(keys or {})}.items():
    bindings.add(key, eager=True, filter=Condition(lambda: not work))(partial(submit, value))
  for key, target in dict(w=InputKeys.Up, a=InputKeys.Left, s=InputKeys.Down, d=InputKeys.Right).items():
    for variant in (key, key.upper()):
      bindings.add(variant, filter=Condition(lambda: not hasattr(get_app().layout.current_control, 'buffer')))(partial(submit, target))
  def mouse(app):
    previous = app.renderer.mouse_handlers.mouse_handlers
    def dispatch(event):
      if event.event_type in (MouseEventType.SCROLL_UP, MouseEventType.SCROLL_DOWN):
        submit(InputKeys.Up if event.event_type == MouseEventType.SCROLL_UP else InputKeys.Down)
      else: return previous[event.position.y][event.position.x](event)
    app.renderer.mouse_handlers.mouse_handlers = defaultdict(lambda: defaultdict(lambda: dispatch))
  footer = [row(*actions)] if actions else []
  content = HSplit([*header, ScrollablePane(HSplit(body), max_available_height=sys.maxsize), *footer], width=Dimension())
  app = Application(layout=Layout(Frame(content, title=title), focused_element=focus), key_bindings=bindings, style=STYLE, refresh_interval=.25, color_depth=ColorDepth.TRUE_COLOR if os.environ.get('COLORTERM') in ('truecolor', '24bit') or 'WT_SESSION' in os.environ else None, after_render=mouse, full_screen=True, erase_when_done=True, mouse_support=True)
  async def run_work():
    try: submit(await asyncio.to_thread(work))
    except Exception as error: submit('Sync failed: ' + str(error))
  async def expire():
    await asyncio.sleep(max(0, deadline - time.monotonic()))
    submit('time')
  return app.run(pre_run=lambda: app.create_background_task(run_work() if work else expire()) if work or deadline else None)

def choices(labels, selected=0):
  options = RadioList(list(enumerate(labels)), default=selected, select_on_focus=True, show_numbers=True)
  options.window.wrap_lines = Condition(lambda: True)
  rows = [index for index, label in enumerate(labels) for _ in label.split('\n')]
  def click(event):
    if event.button == MouseButton.LEFT and event.event_type == MouseEventType.MOUSE_UP and 0 <= event.position.y < len(rows):
      submit(rows[event.position.y])
    else: return NotImplemented
  options.control.mouse_handler = click
  def move(event, step):
    options.current_value = options._selected_index = (options._selected_index + step) % len(labels)
  for key, step in [('up', -1), ('down', 1)]:
    options.control.key_bindings.add(key)(partial(move, step=step))
  for key in ('enter', ' ', *'123456789'[:len(labels)]):
    options.control.key_bindings.add(key)(lambda event: submit(int(event.data)-1 if event.data.isdecimal() else options.current_value))
  return options

def text_area(text):
  return TextArea(text=str(text), read_only=True, scrollbar=True, wrap_lines=True, height=min(max(5, shutil.get_terminal_size().lines - 5), str(text).count('\n') + 3))

def message(text, title=''):
  area = text_area(text)
  return view(title, [area], [('Close', None)], keys={'enter': None, 'left': None}, focus=area)

def choice_texts(q):
  """Choices as text. An answer that is a picture shows its description."""
  images = q.get('choiceImages') or []
  return [(images[i].get('alt') or f'Picture {i + 1}') if i < len(images) and images[i] else text for i, text in enumerate(q['choices'])]

def details(q, choice=-1, show_key=True):
  answer = q['answer']
  chosen = '' if choice == -1 else ('✓ ' if show_key and answer is not None and choice == answer else '✗ ' if show_key and answer is not None else '') + 'Choice: ' + choice_texts(q)[choice] + '\n'
  return chosen + ('' if not show_key else 'Answer: Not verified.' if answer is None else '✓ Answer: ' + choice_texts(q)[answer])

def review(misses):
  return f'Wrong: {len(misses)}\n' + ('\n'.join(q['question'] + '\n' + details(q, chosen) + '\n' for q, chosen in misses) if misses else 'No wrong answers in this session.')

def session(questions, answers):
  return [(q, chosen) for q, chosen in zip(questions, answers) if q['answer'] is not None and chosen not in (-1, q['answer'])]

def pick(data, mode, study):
  if mode == 'today':
    due, fresh, count, _ = today_plan(data, study)
    return mix_topics(due[:study['maxReviews']]) + mix_topics(random.sample(fresh, count))
  questions = {'boss': lambda: boss_plan(data, study)[0][:study['boss']['size']], 'exam': lambda: study_pool(data)}.get(mode, lambda: pool(data.questions, *load_filters(data), data['tracking']))()
  return random.sample(questions, min(len(questions), study['mock']['count']) if mode == 'exam' else len(questions))

def requeue(s, q, result):
  # A right answer comes back once per session. Misses and lucky guesses come back every time.
  rights = sum(other is q and s.answers[i] == q['answer'] and not s.event(i).get('guess') for i, other in enumerate(s.questions[:len(s.answers)]))
  gap = s.study[result]['gap'] if result != 'right' else s.study['rightGap'] if rights == 1 else 0
  if q in s.questions[s.index + 1:]: del s.questions[s.questions.index(q, s.index + 1)]
  if s.mode == 'today' and gap: s.questions.insert(min(s.index + 1 + gap, len(s.questions)), q)

def record(s, q, choice):
  """Save an answer and decide when the question comes back."""
  s.answers.append(choice)
  s.times.append(now())
  guess, s.guessing = s.guessing or s.index in s.revealed, False
  if q['answer'] is not None:
    wrong = choice != q['answer']
    s.row(q).setdefault('wrong' if wrong else 'correct', []).append({'at': s.times[-1], **({'answer': q['choices'][choice]} if wrong else {'guess': True} if guess else {})})
    requeue(s, q, 'wrong' if wrong else 'guess' if guess else 'right')
  s.data.change(progress=True)

@lru_cache(maxsize=None)
def local_manual(url):
  """Whether the manual's local copy is a PDF on a drive of this computer, and is there."""
  return isinstance(url, str) and bool(re.fullmatch(r'file:///[A-Za-z]:/[^\\"]+\.pdf', url, re.I)) and Path(unquote_to_bytes(url[8:]).decode(errors='replace')).is_file()

def manual_pages(data, q):
  """(page, link) for each manual page that backs up the answer. The link opens the manual at that page."""
  manual, pages = data['metadata'].get('manual'), q.get('validation', {}).get('pages', [])
  if not isinstance(manual, dict) or not str(manual.get('url')).startswith('https://'): return []
  offset = manual['page_offset'] if type(manual.get('page_offset')) in (int, float) else 0
  url = manual['local'] if local_manual(manual.get('local')) else manual['url']
  return [(f'{page:g}', f'{url}#page={page + offset:g}') for page in pages]

def explanation(data, q):
  """The note, the manual quote and the links that back up an answer, one per line."""
  checks = q.get('validation', {})
  quote = [f"“{checks['quote']['text']}” (manual page {checks['quote']['page']:g})"] if checks.get('quote') else []
  links = [f'Manual page {page}: {url}' for page, url in manual_pages(data, q)] + [str(ref.get('url')) for ref in checks.get('references', []) if str(ref.get('url')).startswith('https://')]
  return [*([q['note']] if q.get('note') else []), *quote, *links]

def feedback(s, q, answered, right, guess, picture):
  """The lines under an answered or revealed question."""
  key, lines = q['answer'], []
  if answered and key is not None: lines.append(Label('✓ Right' if right else '✗ Wrong', style='class:included' if right else 'class:excluded'))
  if key is None: lines.append(Label('No verified answer.'))
  if answered and s.mode == 'boss':
    hits, needed = boss_state(s.study, s.row(q))[1], s.study['boss']['hits']
    lines.append(Label('Miss. Health restored.' if not right else 'Guesses do no damage. Health restored.' if guess else 'Defeated!' if hits >= needed else f"Hit! {needed - hits} to go."))
  if picture: lines.append(picture)
  if q.get('note'): lines.append(Label(q['note']))
  quote = q.get('validation', {}).get('quote')
  if quote: lines.append(Label(f"“{quote['text']}”\n  Manual, page {quote['page']:g}"))
  if pages := manual_pages(s.data, q): lines.append(Label('Manual: page ' + ', '.join(page for page, _ in pages) + '  (m opens it)', style='class:muted'))
  if answered and key is not None:
    again = s.questions.index(q, s.index + 1) - s.index - 1 if q in s.questions[s.index + 1:] else None
    lines.append(Label((f"Again in {again + 1}, then " if again is not None else 'Next: ') + when(schedule(s.study, q['id'], s.row(q))[1]) + '.', style='class:muted'))
  return lines

def ask(s, q, show_key):
  """Show one question and return what the user did."""
  index, answered, exam, key, src = s.index, s.index < len(s.answers), s.mode == 'exam', q['answer'], (q.get('image') or {}).get('src')
  choice = s.answers[index] if answered else -1
  right, texts = answered and choice == key, choice_texts(q)
  marks = lambda i: ('class:included', '✓') if show_key and i == key else ('class:excluded', '✗') if show_key and key is not None and i == choice else ('bold', '›') if i == choice else ('', ' ')
  if answered: options = Label([part for i, text in enumerate(texts) for part in ((marks(i)[0], f' {marks(i)[1]} {i + 1}. {text} '), ('', '\n'))][:-1])
  else:
    options = choices([('✓ ' if show_key and i == key else '') + text for i, text in enumerate(texts)], s.selected)
    options.window.right_margins = []
  can_guess = key is not None and (not answered or right and show_key)
  guess = s.event(index).get('guess') if right else s.guessing
  controls = [('Finish (Enter)' if index + 1 == len(s.questions) else 'Next (Enter)', 'next', 'class:primary')] if answered else []
  if can_guess: controls.append((('✓ ' if guess else '') + ('Lucky guess (5)' if answered else "I'm guessing (5)"), 'guess', 'class:included' if guess else ''))
  tools = [('Back (←)', 'back')] + ([] if exam else [('Note (8)', 'note'), ('Reveal (9)', 'reveal', '', not show_key), (f'Wrong: {len(session(s.questions, s.answers))} (7)', 'wrong')])
  asks = src and q['image'].get('when') != 'answer'
  if src and (asks or show_key): tools.append(('Open picture (p)', 'picture'))
  if show_key and manual_pages(s.data, q): tools.append(('Manual (m)', 'manual'))
  tools.append(('End (0)', 'end'))
  remaining = lambda: '%02d:%02d' % divmod(max(0, s.limit - s.elapsed()) if s.limit else s.elapsed(), 60)
  header = [Label(lambda: f'{index + 1} of {len(s.questions)}  {bar(len(s.answers), len(s.questions))}  {remaining()}', style='bold')]
  body = [Label('')]
  if s.mode == 'boss':
    missed, hits, _ = boss_state(s.study, s.row(q))
    body.append(Label(f"Boss: missed {plural(missed, 'time')}  Health: " + '♥' * max(0, s.study['boss']['hits'] - hits) + '♡' * min(hits, s.study['boss']['hits'])))
  def picture(image, lines=18):
    size = shutil.get_terminal_size()
    drawn = picture_text(image['src'], max(10, size.columns - 6), max(6, min(lines, size.lines - len(q['choices']) - 12)))
    return Label(drawn) if drawn else Label('[Picture: ' + (image.get('alt') or 'press p to open it') + ']', style='class:muted')
  shown = [item for i, image in enumerate(q.get('choiceImages') or []) if image and (drawn := picture_text(image['src'], 40, 10)) for item in (Label(f'{i + 1}.'), Label(drawn))]
  body += [Label(q['question'], style='bold'), Label('')] + ([picture(q['image']), Label('')] if asks else []) + shown + [options, Label('')]
  if show_key: body += feedback(s, q, answered, right, guess, picture(q['image']) if src and not asks else None)
  keys = {'left': 'back', 'right': 'next' if answered else lambda: options.current_value, '0': 'end', **({'5': 'guess', 'g': 'guess'} if can_guess else {}), **({'enter': 'next'} if answered else {}), **({} if exam else {'7': 'wrong', '8': 'note'}), **({} if exam or show_key else {'9': 'reveal'}), **({'p': 'picture'} if src and (asks or show_key) else {}), **({'m': 'manual'} if show_key and manual_pages(s.data, q) else {})}
  first = [button(*item) for item in controls]
  action = view({'today': "Today's session", 'exam': 'Mock exam', 'boss': 'Boss round'}.get(s.mode, 'Practice'), body + ([row(*first)] if first else []) + [row(*tools)], keys=keys, focus=first[0] if answered else options, header=header, deadline=s.started + s.limit if s.limit else None)
  if not answered: s.selected = options.current_value
  return action

def test(data, mode='practice'):
  study = read_study(data)
  questions, exam = pick(data, mode, study), mode == 'exam'
  if not questions: return message('Nothing ready. Change the filters or come back later.')
  s = SimpleNamespace(data=data, mode=mode, study=study, questions=questions, answers=[], times=[], revealed=set(), index=0, selected=0, guessing=False, started=time.monotonic(), limit=study['mock']['minutes'] * 60 if exam else 0)
  s.elapsed = lambda: int(time.monotonic() - s.started)
  s.row = lambda q: data['tracking'].setdefault(q['id'], {})
  s.event = lambda i: next((event for event in s.row(questions[i]).get('correct', []) if event['at'] == s.times[i]), {})
  reason, unsaved = '', False
  while 0 <= s.index < len(questions):
    q, answered = questions[s.index], s.index < len(s.answers)
    if not s.row(q).get('viewed'): s.row(q)['viewed'], unsaved = now(), True
    action = ask(s, q, not exam and (s.index in s.revealed or answered and study['feedback']))
    if action == 'reveal': s.revealed.add(s.index)
    elif action == 'picture': open_picture(q['image']['src'])
    elif action == 'manual': open_link(manual_pages(data, q)[0][1])
    elif action == 'wrong': message(review(session(questions, s.answers)), 'Wrong')
    elif action == 'note':
      message('\n'.join(explanation(data, q)) or 'No note.', 'Note')
    elif action == 'guess':
      if not answered: s.guessing = not s.guessing
      else:
        event = s.event(s.index)
        if not event.pop('guess', False): event['guess'] = True
        if s.index == len(s.answers) - 1: requeue(s, q, 'guess' if event.get('guess') else 'right')
        data.change(progress=True)
    elif action in (None, 'end', 'time'):
      reason = 'Time is up.' if action == 'time' else 'Ended early.'
      break
    else:
      if action != 'back' and not answered:
        record(s, q, action)
        unsaved = False
        if study['feedback'] and not exam: continue
      s.index += -1 if action == 'back' else 1
      s.selected = 0
  if unsaved: data.change(progress=True)
  if s.index < 0: return
  return results(data, mode, study, questions, s.answers, reason, min(s.elapsed(), s.limit or s.elapsed()))

def results(data, mode, study, questions, answers, reason, seconds):
  scored = [q for q in questions if q['answer'] is not None]
  correct, again = sum(chosen == q['answer'] for q, chosen in zip(questions, answers)), 'Start again (Enter)'
  score = {'at': now(), 'right': correct, 'total': len(scored), 'pass': study['mock']['pass'], 'seconds': seconds}
  if mode == 'today':
    first = {}
    for q, chosen in zip(questions, answers): first.setdefault(q['id'], chosen == q['answer'])
    due, _, count, following = today_plan(data, study)
    heading, text = 'Session ended early' if reason else 'Session complete', f"{sum(first.values())} of {len(first)} right first time. " + (f"{plural(len(due), 'review')} still due." if due else f'Next review {when(following)}.' if following else '')
    again = 'Another session (Enter)' if due or count else None
  elif mode == 'boss':
    states = {q['id']: boss_state(study, data['tracking'].get(q['id'])) for q in questions[:len(answers)]}
    heading, text = 'Boss round', f"{correct} right, {len(answers) - correct} missed, {sum(hits >= study['boss']['hits'] for _, hits, _ in states.values())} defeated."
    again = 'Another boss round (Enter)' if boss_plan(data, study)[0] else None
  elif mode == 'exam' and reason != 'Ended early.':
    data['exams'] = read_scores(data.get('exams')) + [score]
    data.change(progress=True)
    heading, text = 'Passed' if passed(score) else 'Not passed yet', f"{reason} {correct} of {len(scored)} correct ({100 * correct // len(scored)}%). You needed {-(-len(scored) * score['pass'] // 100)}.\n\n{score_chart(data)}".strip()
  else:
    heading = 'Mock exam ended early' if mode == 'exam' else 'Completed' if not scored else 'Passed' if passed(score) else 'Keep practicing'
    text = f'{correct} of {len(answers)} answered were right. This score was not saved.' if mode == 'exam' else f'{correct} of {len(scored)} correct. {reason}'
  seen = {q['id']: (q, chosen) for q, chosen in reversed(session(questions, answers))}
  text += f'\n\n{streak_text(data, study)}\n\n' + review(list(reversed(seen.values())))
  buttons = ([button(again, 'start', 'class:primary')] if again else []) + [button('Home', None)]
  return view(heading, [text_area(text)], buttons, focus=buttons[0])

def streak_text(data, study):
  current, best, today, left, week = streak_info(data, study)
  goal = study['streak']['answers']
  return f"{f'{current}-day streak' if current else 'No streak yet'}  {week}  " + ', '.join(filter(None, ['done today' if today >= goal else f'{today} of {goal} today', f"best {plural(best, 'day')}" if best > current else '', f"{plural(left, 'free miss')} left this {study['streak']['per']}" if current and study['streak']['misses'] else '']))

def local(at, form='%d %b %Y %H:%M'): return datetime.fromtimestamp(at / 1000).strftime(form)
def tab_row(tabs, current):
  return row(*((tab, ('tab', tab), 'class:primary' if tab == current else '') for tab in tabs))

def history(data):
  tab, notes = 'Answers', False
  while tab:
    scores = tab == 'Mock exams' and read_scores(data.get('exams'))
    area = text_area(score_chart(data) if tab == 'Mock exams' else history_text(data, notes))
    action = view('History', [tab_row(('Answers', 'Mock exams'), tab), area], ([('Clear scores', 'clear', 'class:excluded')] if scores else []) + ([(('✓' if notes else ' ') + ' Show explanations', 'notes')] if tab == 'Answers' else []) + [('Close', None)], focus=area)
    if action == 'clear' and view('Clear scores', [Label('Clear scores on all devices?')], [('Clear scores', True), ('Cancel', None)]):
      at = clock()
      data['resets'], data['exams'] = {**read_resets(data.get('resets')), 'exams': [at, at]}, []
      data.change(progress=True)
    notes = notes != (action == 'notes')
    tab = action[1] if isinstance(action, tuple) else tab if action in ('clear', 'notes') else None

def options(data, tab='Study'):
  """Options has a Study tab and a Sync tab, like the web app. Return the open database, which changes when you link a file."""
  while tab:
    if tab == 'Study': tab = options_form(data)
    else: data, tab = settings(data)
  return data

def score_chart(data):
  scores = read_scores(data.get('exams'))[-30:]
  return '\n'.join(f"{local(read_time(s['at']))}  {bar(s['right'], s['total'])}  {100 * s['right'] // s['total']:3}% ({s['right']}/{s['total']})  {'passed' if passed(s) else 'not passed'}" for s in scores) or 'No mock exams yet.'

def history_text(data, notes=False):
  days, questions = defaultdict(list), {q['id']: q for q in data.questions}
  for key, tracked in data['tracking'].items():
    if key in questions:
      for at, result, answer in attempts(tracked): days[add_days(at, 0)].append((at, result, answer, questions[key]))
  text = []
  for day, events in sorted(days.items(), reverse=True):
    text.append(f"{local(day, '%a %d %b %Y')}: {sum(event[1] != 'wrong' for event in events)} of {len(events)} right")
    for at, result, answer, q in sorted(events, key=lambda event: -event[0]):
      text.append(f"  {local(at, '%H:%M')} {'✗' if result == 'wrong' else '✓'} {q['question']}" + (f"\n          You chose: {choice_texts(q)[q['choices'].index(answer)] if answer in q['choices'] else answer}" if result == 'wrong' else ' (lucky guess)' if result == 'guess' else ''))
      if notes: text += ['          ' + line.replace('\n', '\n          ') for line in explanation(data, q)]
  return '\n'.join(text) or 'No answers yet.'

def ready_text(data, study):
  topics = defaultdict(Counter)
  for q in study_pool(data):
    tracked = data['tracking'].get(q['id'])
    name = ((q.get('topic') or '').strip() or 'No topic').replace('_', ' ')
    topics[name[0].upper() + name[1:].lower()]['ready' if right_days(tracked) >= study['readyDays'] else 'started' if attempts(tracked) else 'new'] += 1
  lines = [f"{bar(count['ready'], sum(count.values()))}  {count['ready']} of {sum(count.values())} ready, {count['started']} started  {name}" for name, count in sorted(topics.items(), key=lambda item: item[1]['ready'] - sum(item[1].values()))]
  return f"Ready means right on {plural(study['readyDays'], 'separate day')}, with no wrong answer or lucky guess since.\n\n" + '\n'.join(lines)

def options_form(data):
  study, notice = read_study(data), ''
  fields, feedback = {label: ', '.join(value) if isinstance(value := setting(study, path), list) else value for label, path, *_ in RULES}, study['feedback']
  while action := form('Options', fields, [('Save', 'save', 'class:primary'), ('Defaults', 'defaults'), ('Close', None)], notice, [tab_row(('Study', 'Sync'), 'Study'), row(button(('✓' if feedback else ' ') + ' Show answers right away', 'feedback'))]):
    if isinstance(action, tuple): return action[1]
    if action == 'feedback':
      feedback = not feedback
      continue
    if action == 'defaults':
      fields, feedback = {label: study['exam'] if path == 'exam' else ', '.join(value) if isinstance(value := setting(STUDY, path), list) else value for label, path, *_ in RULES}, STUDY['feedback']
      continue
    changed, notice = {**deepcopy(study), 'feedback': feedback}, ''
    for rule in RULES:
      text = fields[rule[0]].text.strip()
      value = (int(text) if re.fullmatch(r'\d+', text, re.A) else None) if len(rule) == 4 else [part.strip() for part in text.split(',') if part.strip()] if rule[2] == 'waits' else text
      if not fits(rule, value):
        notice = f"{rule[0][0].upper() + rule[0][1:]}: " + (f'use a whole number from {rule[2]} to {rule[3]}.' if len(rule) == 4 else {'date': 'use a date such as 2027-01-31, or leave it blank.', 'period': 'use week or month.'}.get(rule[2], 'use waits such as 5h or 1d.'))
        break
      setting(changed, rule[1], value)
    if not notice: return save_study(data, changed)

WINDOWS_NAMES = {'CON', 'PRN', 'AUX', 'NUL', *(f'{port}{n}' for port in ('COM', 'LPT') for n in range(10))}
def files_folder(): return Path(__file__).resolve().parent
def deck_name(text): return '' if (name := re.sub(r'[^\w .-]', '', str(text or ''))[:80].strip(' .')).split('.')[0].upper() in WINDOWS_NAMES else name
def deck_files():
  """Each deck is a database file next to this script. Return each file's deck ID."""
  found = {}
  for path in sorted(files_folder().glob('*.json')):
    with suppress(Exception): found[path] = json.loads(path.read_text(encoding='utf-8-sig'))['metadata'].get('deck')
  return found

def open_deck():
  global BANK, LOCAL_BANK
  folder, files = files_folder(), list(deck_files())
  field = TextArea('', multiline=False, style='class:field')
  picker = choices([path.stem + (' (open)' if path.resolve() == BANK.resolve() else '') for path in files])
  action = view('Decks', [Label('Decks are .json files in this folder. Sync shares them with your other devices.'), Label(''), picker, Label(''), Label('New deck name'), field], [('Edit', 'edit'), ('New deck', 'new', 'class:primary'), ('Close', None)], focus=picker)
  if action is None: return None
  if action == 'edit':
    edit_bank()
    return Store()
  if action == 'new':
    name = deck_name(field.text)
    path = folder / (name + '.json')
    require(name and not path.exists(), 'Enter a new deck name.')
    write_database(path, {'metadata': {'title': name, 'deck': uuid4().hex}, 'questions': [], **deepcopy(DEFAULT_PROGRESS)})
  else: path = files[action]
  previous = BANK, LOCAL_BANK
  BANK = LOCAL_BANK = path
  try: return Store()
  except Exception:
    BANK, LOCAL_BANK = previous
    raise ValueError(f'{path.name} is not a deck file.') from None

def filters_for(q, tracking):
  row = tracking.get(q['id'], {})
  return {('history', title) for title, field, present in HISTORY if bool(row.get(field)) == present} | {('tag', t) for t in q.get('tags', [])} | {('source', s['name']) for s in q.get('sources', []) if s.get('name')}

def pool(bank, included=(), excluded=EXCLUDED, tracking=None):
  included, excluded, tracking = set(included), set(excluded), tracking or {}
  history = {t for t in included if t[0] == 'history'}
  tags = included - history
  return [q for q in bank if not (excluded & (filters := filters_for(q, tracking))) and (not history or filters & history) and (not tags or filters & tags)]

def load_filters(data):
  if not valid_filters(data.get('filters')): return set(), set(EXCLUDED)
  included, excluded = (set(map(tuple, data['filters'][key])) for key in ('included', 'excluded'))
  return included - excluded, excluded

def save_filters(data, included, excluded):
  data['filters'] = {key: sorted(map(list, values)) for key, values in zip(('included', 'excluded'), (included, excluded))}
  data['filters_updated'] = clock()
  data.change(progress=True)

def tag_names(data):
  return sorted(set(data.definitions) | {tag for q in data.questions for tag in q.get('tags', [])})

HELP = """Deck: the open deck. Decks lists them, makes new ones and edits questions.
Today's session: start here each day. Reviews come first, then new questions.
Practice all, Mock exam, Boss round: practice everything, sit a mock exam, or replay misses.
Streak and Ready: your streak and how ready you are.
History, Options, Save, Sync: past answers and scores, settings, a copy of the deck, and your other devices.
Filters: choose one to include it, again to exclude, again to clear. The Filters button hides or shows them.
Clear selection clears your included filters. Reset erases one kind of record on every device.
In a quiz: 1 to 4 answer, Enter moves on, 5 marks a guess, 8 shows the note, 9 reveals the answer, 0 ends.
Move with Tab or the arrow keys. Esc goes back."""

def home(data, notice='', work=None):
  study, tracking = read_study(data), data['tracking']
  included, excluded = load_filters(data)
  counts = Counter(tag for q in data.questions for tag in filters_for(q, tracking))
  groups = [('Progress', [('history', title) for title, _, _ in HISTORY]), ('Tags', [('tag', tag) for tag in tag_names(data)]), ('Sources', sorted(tag for tag in counts if tag[0] == 'source'))]
  count, questions = len(pool(data.questions, included, excluded, tracking)), study_pool(data)
  due, _, fresh, following = today_plan(data, study)
  bosses, beaten, next_boss = boss_plan(data, study)
  ready = sum(right_days(tracking.get(q['id'])) >= study['readyDays'] for q in questions if q['id'] in tracking)
  control = lambda text, value, style='', enabled=True: button(text, value, style, enabled and not work)
  sync_control = Label(lambda: 'Syncing ' + '|/-\\'[int(time.monotonic() * 6) % 4]) if work else control('Sync'.center(12), 'sync')
  if work: sync_control.window.content.focusable = Condition(lambda: True)
  reviews = min(len(due), study['maxReviews'])
  days = round((exam_time(study['exam']) - add_days(clock(), 0)) / DAY) if study['exam'] else -1
  first = control(f"Today's session (Enter): {plural(reviews, 'review')}, {fresh} new" if reviews or fresh else f'All caught up. Next review {when(following)}' if following else 'No questions match', 'today', 'class:primary', bool(reviews or fresh))
  columns = shutil.get_terminal_size().columns - 5
  line = lambda: Label('─' * columns, style='class:muted')
  body = [Label(notice, style='bold')] if notice else []
  body += [row(Label('Deck: ' + (BANK.stem if BANK.name != 'db.json' else 'Practice Test'), style='bold', dont_extend_width=True), control('Decks', 'decks'), control('Help', 'help')), first,
    row(control(f'Practice all: {count}', 'practice', enabled=bool(count)), control(f"Mock exam: {min(len(questions), study['mock']['count'])}", 'exam', enabled=bool(questions)),
      control(f'Boss round: {len(bosses)} ready' if bosses else f'Boss round: next {when(next_boss)}' if next_boss else f'Boss round: {beaten} defeated' if beaten else 'Boss round: no misses yet', 'boss', enabled=bool(bosses))),
    line(), Label(streak_text(data, study) + (f". Exam in {plural(days, 'day')}" if days > 0 else '. Exam today' if days == 0 else '')),
    row(control(f"{100 * ready // len(questions) if questions else 0}% ready  {bar(ready, len(questions))}  {ready} of {plural(len(questions), 'question')}", 'ready')),
    line(), row(control('History'.center(12), 'history'), control('Options'.center(12), 'options'), control('Save'.center(12), 'save'), sync_control),
    line()]
  # The filters fold away, and this device remembers how they were left. They start open.
  unfolded = filters_open()
  body.append(row(control(f"{'▾' if unfolded else '▸'} Filters: {count} of {len(data.questions)}", 'fold'), *([Label([('class:included', ' ✓ Include '), ('', ' '), ('class:excluded', ' ✗ Exclude ')], dont_extend_width=True)] if unfolded else [])))
  if unfolded: body.append(
    row(control('Clear selection', ('filter', None), enabled=bool(included)), *(control('Reset ' + field, ('reset', field), 'class:excluded', counts['history', title] != (len(data.questions) if field == 'viewed' else 0)) for title, field, _ in HISTORY)))
  # Every filter gets the same width so names and counts line up in columns.
  across = max(1, columns // 36)
  width = columns // across - 12
  for title, tags in groups if unfolded else []:
    if tags: body += [Label(''), Label(f' {title} '.center(columns, '─'), style='class:muted')]
    for start in range(0, len(tags), across):
      body.append(row(*(control(f"{'✓' if tag in included else '✗' if tag in excluded else ' '} {tag[1] if len(tag[1]) <= width else tag[1][:width - 1] + '…':<{width}} {counts[tag]:>5}", ('filter', tag), 'class:included' if tag in included else 'class:excluded' if tag in excluded else '') for tag in tags[start:start + across])))
  return view(BANK.stem if BANK.name != 'db.json' else 'Practice Test', body, [] if work else [('Exit', None)], focus=sync_control if work else first if reviews or fresh else None, work=work)

def form(title, fields, actions, notice='', extra=()):
  for key, value in fields.items():
    if not isinstance(value, TextArea):
      text, height = value if isinstance(value, tuple) else (value, 1)
      fields[key] = TextArea(str(text), height=height, multiline=height != 1, style='class:field')
  return view(title, [*extra, *(item for key, field in fields.items() for item in (Label(key[0].upper() + key[1:]), field)), Label(notice, style='class:excluded')], actions, focus=next(iter(fields.values())))

def path_dialog(title, default):
  field = TextArea(str(default), multiline=False)
  if form(title, {'path': field}, [(title, True), ('Close', None)]):
    require(nonblank(field.text), 'Choose a database path.')
    return typed_path(field.text).resolve()

def valid_picture(image):
  return image is None or isinstance(image, dict) and isinstance(image.get('src'), str) and bool(re.match(r'data:image/(svg\+xml|png|jpeg|webp|gif)[;,]', image['src'])) and isinstance(image.get('alt', ''), str) and image.get('when') in (None, 'question', 'answer')

def validate(q, allow_blank_tags=False):
  choices, answer, tags = q.get('choices'), q.get('answer'), q.get('tags', [])
  require(all(nonblank(q.get(key)) for key in ('id', 'question')), 'A question needs an ID and text.')
  require(list_of(choices, nonblank) and 2 <= len(choices) <= 4 and len({' '.join(c.split()).lower() for c in choices}) == len(choices), 'Use 2-4 distinct, nonblank choices.')
  require('answer' in q and (answer is None or type(answer) is int and answer in range(len(choices))), 'Answer must be a choice index or null.')
  require(list_of(tags, lambda t: isinstance(t, str) and (allow_blank_tags or t.strip())) and list_of(q.get('sources'), lambda s: isinstance(s, dict) and isinstance(s.get('name', ''), str)), 'Tags must be nonblank text.')
  checks = q.get('validation')
  require(valid_picture(q.get('image')) and list_of(q.get('choiceImages', []), valid_picture), 'A picture needs image data and a text description.')
  require(all(isinstance(q.get(key, ''), (str, type(None))) for key in ('topic', 'note')), 'Topic and note must be text.')
  require(isinstance(checks, dict) and list_of(checks.get('pages', []), lambda page: type(page) in (int, float)) and list_of(checks.get('references', []), lambda row: isinstance(row, dict)), 'Validation pages must be numbers.')
  require('quote' not in checks or isinstance(checks['quote'], dict) and type(checks['quote'].get('page')) in (int, float) and isinstance(checks['quote'].get('text'), str), 'A quote needs a page and text.')
  require(isinstance(q.get('validation'), dict) and list_of(q.get('sources'), lambda source: isinstance(source, dict) and isinstance(source.get('url'), str)), 'A question needs validation and sources with URLs.')

def read_tags(text):
  return list(dict.fromkeys(tag.strip() for tag in text.split(',') if tag.strip()))

def replace_tag(values, old, new):
  return list(dict.fromkeys(new if tag == old else tag for tag in values if tag != old or new is not None))

def edit_bank(tag=False, data=None, draft=None):
  data = data if data is not None else Store()
  old = next(iter(tag_names(data)), None) if tag else next((q['id'] for q in data.questions), None)
  fields, notice = None, ''
  query = TextArea('', multiline=False, style='class:field')
  while True:
    records = data.definitions if tag else {q['id']: q for q in data.questions}
    names = tag_names(data) if tag else [key for key, q in records.items() if query.text.casefold() in json.dumps(q, ensure_ascii=False).casefold()]
    labels = names if tag else [key + '  ' + records[key]['question'].replace('\n', ' ') for key in names]
    picker = choices(labels, names.index(old) if old in names else 0) if names else Label('No tags.' if tag else 'No questions found.')
    if names: picker.window.height = Dimension(max=6)
    if fields is None:
      if tag: fields = {'name': old or '', 'description': (records.get(old, ''), 4)}
      else:
        q = records.get(old, {})
        fields = dict(question=(q.get('question', ''), 2), choices=('\n'.join(q.get('choices', ['', ''])), 4), answer='' if q.get('answer') is None else str(q['answer'] + 1), topic=q.get('topic', ''), tags=', '.join(q.get('tags', [])), note=(q.get('note', ''), 4), picture='')
    label = 'tag' if tag else 'question'
    actions = [('New' if tag else 'New question', 'new'), ('Save ' + label, 'save'), button('Delete ' + label, 'delete', enabled=old is not None), ('Close', None)]
    extra = [picker] if tag else [Label('Search'), query, button('Find', 'find'), picker, Label('Choices: one per line. Answer: choice number, or blank for Unscored.'), Label('Picture: a file path adds or replaces it, "none" removes it. ' + ('This question has a picture.' if records.get(old, {}).get('image') else 'This question has no picture.'))]
    if not tag: actions[-1:-1] = [('Tags', 'tags'), ('Add pictures from a folder', 'pictures')]
    action = form('Tags' if tag else 'Edit database', fields, actions, notice, extra)
    if action is None: return
    if isinstance(action, int) or action in ('new', 'find'):
      old = names[action] if isinstance(action, int) else next(iter(names), None) if action == 'find' else None
      fields, notice = None, ''
      continue
    try:
      if action == 'tags': edit_bank(True, data, fields['tags'])
      elif action == 'pictures':
        folder = TextArea('', multiline=False, style='class:field')
        if form('Add pictures', {'folder': folder}, [('Add', True, 'class:primary'), ('Close', None)], extra=[Label('Name each picture after its question ID, such as MVC000.png.')]):
          notice = add_pictures(data, folder.text)
          fields = None
        continue
      elif tag:
        new, description = (None, None) if action == 'delete' else (fields['name'].text.strip(), fields['description'].text.strip())
        require(new is None or nonblank(new), 'Tags must be nonblank text.')
        require(old is not None or new not in names, 'Tag already exists.')
        if new in names and new != old:
          if not view('Tags', [Label(f'Merge tag "{old}" into "{new}"?')], [('Merge', True), ('Close', None)]): continue
          if description == data.definitions.get(old, ''): description = data.definitions.get(new, '')
        if new is None and not view('Tags', [Label('Delete tag everywhere?')], [('Delete tag', True), ('Close', None)]): continue
        changes = {('question', q['id']): {**q, 'tags': replace_tag(q['tags'], old, new)} for q in data.questions if old is not None and old != new and old in q.get('tags', [])}
        data.change({**changes, **{('tag', name): description if name == new else None for name in (old, new) if name}})
        before = load_filters(data)
        after = tuple(set(replace_tag(values, ('tag', old), ('tag', new) if new is not None else None)) for values in before)
        if before != after: save_filters(data, *after)
        if draft is not None: draft.text = ', '.join(replace_tag(read_tags(draft.text), old, new))
        old, fields = new, None
      elif action == 'save' or view('Edit database', [Label('Delete this question?')], [('Delete question', True), ('Close', None)]):
        q = None
        if action == 'save':
          q = deepcopy(records.get(old) or dict(id='LOCAL-' + uuid4().hex, sources=[], validation={'status': 'not_checked'}))
          while old not in records and any(row['id'] == q['id'] for row in data.questions): q['id'] = 'LOCAL-' + uuid4().hex
          q.update({key: field.text.strip() for key, field in fields.items() if key != 'picture'})
          if picture := fields['picture'].text.strip():
            if picture.lower() == 'none': q.pop('image', None)
            else: q['image'] = {**(q.get('image') or {}), 'src': load_picture(picture)}
          q['choices'] = [line.strip() for line in q['choices'].splitlines() if line.strip()]
          q['answer'] = int(q['answer']) - 1 if q['answer'] else None
          q['tags'] = read_tags(q['tags'])
          if q['choices'] != records.get(old, {}).get('choices'): q.pop('choiceImages', None)
          validate(q)
          if old in records and any(q[key] != records[old][key] for key in ('question', 'choices', 'answer')):
            reminder = 'Edited locally. Recheck the answer.'
            q.update(validation={key: value for key, value in {**q['validation'], 'status': 'not_checked'}.items() if key != 'quote'}, note=q['note'] if reminder in q['note'] else (q['note'] + '\n' + reminder).strip())
        data.change({('question', q['id'] if q else old): q})
        old, fields = q['id'] if q else None, None
      notice = ''
    except Exception as error: notice = str(error)

def keyring_value(name, remove=False):
  try:
    import keyring
    value = keyring.get_password('practice', name) or ''
  except ImportError: return ''
  except keyring.errors.NoKeyringError: return ''
  if value and remove: keyring.delete_password('practice', name)
  return value

def settings(data):
  global BANK
  relay = TextArea(os.environ.get('NOSTR_RELAY') or keyring_value('relay') or 'wss://relay.primal.net', multiline=False)
  account = TextArea('', password=True, multiline=False)
  notice = ''
  while True:
    action = form('Options', {'relay URL': relay, 'private key (blank keeps the saved account in your OS keyring)': account}, [('Save', 'save', 'class:primary'), ('Turn off', 'disable'), ('Unlink' if BANK != LOCAL_BANK else 'Link a file', 'link'), ('Close', None)], notice, [tab_row(('Study', 'Sync'), 'Sync'), Label('Use the same Nostr account and relay on every device.')])
    if isinstance(action, tuple): return data, action[1]
    previous = {}
    try:
      if action in (None, 'disable'):
        if action: keyring_value('relay', remove=True)
        return data, None
      if action == 'save':
        import keyring
        from nostr_sdk import Keys
        url, secret = relay.text.strip(), account.text.strip() or keyring_value('nostr')
        require(url.startswith('wss://') and len(url) > 6, 'Use a wss:// relay URL.')
        require(secret, 'Enter a Nostr private key.')
        Keys.parse(secret)
        previous = {name: keyring.get_password('practice', name) for name in ('nostr', 'relay')}
        for name, value in (('nostr', secret), ('relay', url)):
          keyring.set_password('practice', name, value)
      elif BANK == LOCAL_BANK:
        path = path_dialog('Link a file', BANK)
        if path is None: continue
        with locked(path): loaded = Store(json.loads(path.read_text(encoding='utf-8-sig')))
        keyring_value('relay', remove=True)
        BANK = path
        return loaded, None
      if BANK != LOCAL_BANK:
        with locked(LOCAL_BANK): write_database(LOCAL_BANK, data)
    except BaseException as error:
      for name, value in previous.items():
        with suppress(Exception):
          if value is None:
            keyring.delete_password('practice', name)
          else: keyring.set_password('practice', name, value)
      if not isinstance(error, Exception): raise
      notice = str(error)
      continue
    BANK = LOCAL_BANK
    return Store(), None

def main():
  require(sys.stdin.isatty(), "Run this script in an interactive terminal.")
  try: data, notice = Store(), ''
  except (OSError, ValueError) as error: raise SystemExit(f'Cannot read {BANK.name}: {error}') from None
  with suppress(KeyboardInterrupt):
    while (action := home(data, notice)) is not None:
      notice = ''
      try:
        if action in ('today', 'practice', 'exam', 'boss'):
          while test(data, action) == 'start': pass
        elif action == 'save':
          path = path_dialog('Save', BANK)
          if path is None: continue
          data.change()
          if path != BANK:
            with locked(path): write_database(path, data)
          notice = f'Saved {path.name}.'
        elif action == 'options' or action == 'sync' and (BANK != LOCAL_BANK or not keyring_value('relay')): data = options(data, 'Study' if action == 'options' else 'Sync')
        elif action == 'sync': notice = home(data, work=lambda: sync_all(data))
        elif action == 'history': history(data)
        elif action == 'ready': message(ready_text(data, read_study(data)), 'Readiness')
        elif action == 'decks': data = open_deck() or data
        elif action == 'help': message(HELP, 'Help')
        elif action == 'fold': save_ui(filters_open=not filters_open())
        elif action[0] == 'reset':
          if not view('Reset', [Label(f'Reset “{action[1]}” on all devices?')], [('Reset', True), ('Cancel', None)]): continue
          at = clock()
          data['resets'] = {**read_resets(data.get('resets')), action[1]: [at, at]}
          for identity, record in list(data['tracking'].items()):
            record.pop(action[1], None)
            if not record: del data['tracking'][identity]
          data.change(progress=True)
        else:
          tag = action[1]
          included, excluded = load_filters(data)
          target = excluded if tag in included else None if tag in excluded else included
          if tag is None: included.clear()
          else:
            included.discard(tag)
            excluded.discard(tag)
            if target is not None: target.add(tag)
          save_filters(data, included, excluded)
      except Exception as error: notice = str(error)

if __name__ == "__main__": main()
