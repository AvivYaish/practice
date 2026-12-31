#!/usr/bin/env python3
# Installation: Python 3.9+ and `python -m pip install "prompt_toolkit>=3.0.52,<4" "filelock>=3.13,<4"`
# Sync: `python -m pip install "nostr-sdk==0.45.1" "websockets>=12,<18" "keyring>=24,<26"`
# Pictures (optional): `python -m pip install pillow resvg-py`
# Usage: `python practice.py [--web]`

from collections import Counter, defaultdict
from array import array
from contextlib import closing, contextmanager, suppress
from datetime import datetime, timedelta, timezone
from functools import lru_cache, partial
from copy import deepcopy
from uuid import uuid4
from urllib.parse import quote, unquote, unquote_to_bytes
from urllib.request import urlopen
from itertools import count
from types import SimpleNamespace
from concurrent.futures import ThreadPoolExecutor
import asyncio, base64, gzip, hashlib, hmac, html, io, json, os, platform, random, re, secrets, shutil, sys, textwrap, threading, time, webbrowser, zlib
from pathlib import Path

def source_name(source):
  """The name of a deck's embedded PDF in this folder. The end of it says what is in the file."""
  return re.sub(r"[^\w.-]+", "-", str(source["name"]))[:60].removesuffix(".pdf").strip("-.") + f"-{source['id'][:8]}.pdf"

if __name__ == "__main__":
  from argparse import ArgumentParser
  parser = ArgumentParser(description="Practice questions in the terminal or browser.")
  parser.add_argument("--web", action="store_true", help="Open the webapp on localhost.")
  if parser.parse_args().web:
    from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
    host = "127.0.0.1:8765"
    url = f"http://{host}/index.html"
    folder = Path(__file__).resolve().parent
    manuals = {"/manual.pdf": folder / "manual.pdf"}
    for deck in folder.glob("*.json"):  # Each deck names its manual, and can name a local copy in another folder.
      with suppress(Exception):
        named = json.loads(deck.read_text(encoding="utf-8-sig"))["metadata"]["manual"]
        for link, source in named.get("files", {}).items():
          if (copy := folder / source_name(source)).is_file(): manuals["/" + link.split("?")[0].rsplit("/", 1)[-1]] = copy
        served = "/" + named["url"].split("?")[0].rsplit("/", 1)[-1]
        if served.lower().endswith(".pdf"): manuals.setdefault(served, folder / served[1:])  # Never serve any other file.
        else: served = "/manual.pdf"
        copy = Path(unquote_to_bytes(named["local"].removeprefix("file:///")).decode())
        if copy.suffix.lower() == ".pdf" and copy.is_file(): manuals[served] = copy
    class Handler(SimpleHTTPRequestHandler):
      def send_head(self):
        """Serve the web app and its manuals and nothing else, and only to pages on this address."""
        if self.path.split("?")[0] in ("/", "/index.html", *manuals) and self.headers.get("Host") == host: return super().send_head()
        self.send_error(404)
      def do_POST(self):
        """The app's Reset button: have the browser erase what it keeps for this address, even if its storage is damaged."""
        if self.path != "/reset" or self.headers.get("Host") != host or self.headers.get("Origin") != "http://" + host: return self.send_error(404)
        self.send_response(204)
        self.send_header("Clear-Site-Data", '"storage"')
        self.end_headers()
      def list_directory(self, path): self.send_error(404)  # Without index.html, "/" would list the folder.
      def end_headers(self):
        # After an update, the browser gets the new page at once. No other site can put this one in a frame.
        for name, value in (("Cache-Control", "no-cache"), ("X-Content-Type-Options", "nosniff"), ("X-Frame-Options", "SAMEORIGIN")): self.send_header(name, value)
        super().end_headers()
      def translate_path(self, path):
        return str(manuals.get(path.split("?")[0]) or super().translate_path(path))
    ThreadingHTTPServer.allow_reuse_address = os.name != "nt"  # Windows would let a second server take over the address.
    try:
      server = ThreadingHTTPServer(("127.0.0.1", 8765), partial(Handler, directory=str(folder)))
    except OSError as error:
      with suppress(OSError), urlopen(url, timeout=3) as page:
        if b"<title>Practice Test</title>" in page.read(5000):
          webbrowser.open(url)
          raise SystemExit(f"Already running at {url}.") from None
      raise SystemExit(f"Cannot serve {url}: {error}") from None
    with server, suppress(KeyboardInterrupt):
      webbrowser.open(url)
      print(f"Serving {url}. Press Ctrl+C to stop.", flush=True)
      server.serve_forever()
    raise SystemExit

try:
  from filelock import FileLock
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
  from prompt_toolkit.widgets import Button, Frame, Label as Text, RadioList, TextArea
  from prompt_toolkit.utils import get_cwidth
except ImportError:
  raise SystemExit('Install once: python -m pip install "prompt_toolkit>=3.0.52,<4" "filelock>=3.13,<4"') from None

BANK = Path(__file__).with_name("db.json")
EXCLUDED = (("tag", "Unreliable"), ("tag", "AI"))
HISTORY = (("Wrong", "wrong", True), ("Correct", "correct", True), ("Skipped", "skipped", True), ("Unviewed", "viewed", False))
SETTINGS = ("study", "filters_updated", "resets", "exams")
UI_STATE = Path(__file__).with_name("practice.ui")  # What this device remembers about the screen. It is not part of any deck.
DEFAULT_PROGRESS = {"tracking": {}, "filters": {"included": [], "excluded": list(map(list, EXCLUDED))}, "progress_updated": 0}

def locked(path=None):
  return FileLock((path or BANK).with_suffix(".lock"), timeout=10)

def question_pictures(q):
  return [image for image in [q.get("image"), *(q["images"] if isinstance(q.get("images"), list) else []), *(q["choiceImages"] if isinstance(q.get("choiceImages"), list) else [])] if isinstance(image, dict)] if isinstance(q, dict) else []
def pictures_of(q, when=None):
  """The pictures that show with the question or with the answer. Without `when`, all of them."""
  return [image for image in [q.get('image'), *(q.get('images') or [])] if image and (when is None or (image.get('when') or 'question') == when)]

def set_pictures(q, images):
  for key in ('image', 'images'): q.pop(key, None)
  if images: q['image'] = images[0]
  if images[1:]: q['images'] = images[1:]

@lru_cache(maxsize=10000)
def plain(text):
  """Markdown without its marks, since the terminal shows plain text."""
  kept, text = [], re.sub(r'(?m)^\s*```.*\n?', '', text or '')
  text = re.sub(r'\\([\\`*~=\[\]!#>|-])', lambda match: kept.append(match[1]) or f'\0{len(kept) - 1}\0', text)
  for pattern, new in ((r'(?m)^#{1,6}\s+', ''), (r'(?m)^(\s*)[-*]\s+(?=\S)', r'\1• '), (r'(?m)^\s*>\s?', '  '), (r'(?m)^\s*\|[\s:|-]+\n', ''), (r'!\[([^\]]*)\]\([^)\s]+\)', lambda match: f"[{match[1] or 'Picture'}]"),
      (r'\[([^\]]+)\]\((https?://[^\s)]+)\)', r'\1 (\2)'), *[(r'(\*\*|~~|==|\*|`)(?=\S)(.+?)(?<=\S)\1', r'\2')] * 2): text = re.sub(pattern, new, text)
  return re.sub('\0(\\d+)\0', lambda match: kept[int(match[1])], text)

def pack_pictures(data):
  """A file stores each picture once under "pictures", and questions point at it with "#key"."""
  keys = {}
  ref = lambda image: image and {**image, "src": "#" + str(keys.setdefault(image["src"], len(keys)))}
  questions = [{**q, **({"image": ref(q["image"])} if q.get("image") else {}), **({"images": list(map(ref, q["images"]))} if q.get("images") else {}), **({"choiceImages": list(map(ref, q["choiceImages"]))} if q.get("choiceImages") else {})} for q in data["questions"]]
  return {**data, "pictures": {str(key): src for src, key in keys.items()}, "questions": questions}
def unpack_pictures(raw):
  pictures = raw.pop("pictures", None) if isinstance(raw, dict) else None
  if isinstance(pictures, dict) and isinstance(raw.get("questions"), list):
    for image in (image for q in raw["questions"] for image in question_pictures(q)):
      if isinstance(image.get("src"), str) and image["src"][:1] == "#": image["src"] = pictures.get(image["src"][1:], image["src"])
  return raw

def patiently(action, path, *rest, **options):
  """Do something with a file. On Windows, a cloud drive or virus scanner can hold it for a moment."""
  for wait in (.05, .1, .2, .4, .8, None):
    try: return action(path, *rest, **options)
    except PermissionError:
      if wait is None: raise PermissionError(f"{path.name} is in use by another program, or protected. Try again.") from None
      time.sleep(wait)
def read_json(path): return json.loads(patiently(Path.read_text, path, encoding="utf-8-sig"))
def read_deck(path):
  """Open another deck file, or say plainly why not."""
  require(path.is_file(), f'There is no file {path.name} there.')
  try:
    with locked(path): deck = Store(read_json(path))
    deck.path = path
    return deck
  except (json.JSONDecodeError, UnicodeDecodeError, TypeError, AttributeError): raise ValueError(f"{path.name} is not a deck file.") from None
  except ValueError as error: raise ValueError(f"{path.name}: {error}") from None
def to_json(data): return json.dumps(data, ensure_ascii=False, indent=2)
written = None, ""  # The questions last written and their text. They are nearly the whole file and rarely change.
def write_database(path, data):
  """Swap in the new database file in one step. The caller holds the lock."""
  global written
  mine = written  # Another thread may be writing another deck.
  if mine[0] is not data["questions"]:
    packed = pack_pictures(data)
    written = mine = data["questions"], to_json({key: packed[key] for key in ("pictures", "questions")})
  write_file(path, to_json({key: value for key, value in data.items() if key not in ("questions", "pictures")})[:-2] + "," + mine[1][1:] + "\n")
def write_file(path, text): write_bytes(path, text.encode("utf-8").replace(b"\n", os.linesep.encode()))
def write_bytes(path, data):
  """Replace a file in one step, so a crash never leaves half of it."""
  temporary = path.with_suffix(f".{threading.get_ident()}.tmp")
  with temporary.open("wb") as file:
    file.write(data)
    file.flush()
    os.fsync(file.fileno())
  patiently(temporary.replace, path)
def version_of(path): return path, (state := path.stat()).st_mtime_ns, state.st_size, state.st_ino

def read_ui():
  with suppress(OSError, ValueError):
    state = json.loads(UI_STATE.read_text(encoding="utf-8"))
    if isinstance(state, dict): return state
  return {}
def filters_open(): return read_ui().get("filters_open") is not False
UI_LOCK = threading.Lock()
def save_ui(**changes):
  with UI_LOCK, suppress(OSError): write_file(UI_STATE, json.dumps({**read_ui(), **changes}) + "\n")

def require(valid, message):
  if not valid: raise ValueError(message)
def clock(): return int(time.time() * 1000)
def now(): return datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
@lru_cache(maxsize=None)
def read_time(text):
  at = datetime.fromisoformat(text.replace("Z", "+00:00"))
  require(1970 <= at.year < 3000, "Impossible date.")  # Windows can't work with dates outside this range.
  return at.timestamp() * 1000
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

def edited(metadata): return metadata.get("sync_edits", {}).get("questions", {})  # The version of each question changed or deleted here.
PICKED = defaultdict(set)  # The names of the hand-picked sets each question is in. They show up as sources.
class Store(dict):
  def __init__(self, raw=None, known=None):
    # `known` is a deck whose questions and metadata have been checked already.
    self.path, self.version = BANK, None  # Its file, and which version of that this is.
    if raw is None:
      with locked(): raw, self.version = read_json(BANK), version_of(BANK)
    require(isinstance(raw, dict), "Invalid deck.")
    super().__init__(deepcopy(DEFAULT_PROGRESS) | (raw if known and raw.get("questions") is known.questions else unpack_pictures(raw)))
    metadata = self.setdefault("metadata", {})
    # Damaged filters or a damaged clock are no reason to refuse a whole deck.
    if not valid_filters(self["filters"]): self["filters"] = deepcopy(DEFAULT_PROGRESS["filters"])
    for key in ("progress_updated", "filters_updated"):
      if type(self.get(key, 0)) is not int or self.get(key, 0) < 0: self[key] = 0
    require(isinstance(self.get("questions"), list) and isinstance(metadata, dict) and all(isinstance(q, dict) and isinstance(q.get("id"), str) for q in self.questions), "Invalid questions.")
    same = known and self.questions is known.questions and metadata is known["metadata"]
    self.revision = known.revision if same else json.dumps([self.questions, metadata])
    if not known or self.revision != known.revision:
      for q in self.questions: validate(q, allow_blank_tags=True)
      require(len({q["id"] for q in self.questions}) == len(self.questions), "Question IDs must be unique.")
      require(isinstance(metadata.get("manual"), (dict, type(None))), "Invalid manual.")
      require(isinstance(metadata.get("tag_definitions", {}), dict) and all(isinstance(text, (str, type(None))) for text in metadata.get("tag_definitions", {}).values()), "Invalid tag definitions.")
    validate_snapshot(dict(self, updated=self["progress_updated"]))
    with suppress(AttributeError, TypeError):
      for name, ids in metadata.get("sets", {}).items():
        for key in ids: PICKED[key].add(name)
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

  def change(self, changes=None, imported=False, progress=False, renamed=None, manual=None, sets=None):
    # True means progress changed here. A dict is progress that was downloaded.
    with locked(self.path):
      current = self if self.version == version_of(self.path) else Store(read_json(self.path), self)
      require(changes is None or current.revision == self.revision, "Database changed elsewhere. Reopen the editor before saving.")
      raw = {**self, "questions": current.questions, "metadata": current["metadata"]} if changes is None else {**current, "metadata": deepcopy(current["metadata"])}
      # A new ID keeps the question's place and takes its progress along.
      rename = lambda rows: {renamed[1] if renamed and key == renamed[0] else key: row for key, row in rows.items()}
      raw["tracking"], metadata = dict(raw["tracking"]), raw["metadata"]
      if changes is not None:
        rows = {"question": rename({q["id"]: q for q in raw["questions"]}), "tag": metadata.setdefault("tag_definitions", {})}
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
        if manual: metadata["manual"] = manual
        if sets is not None: metadata["sets"], metadata["extras_edited"] = sets, max(clock(), metadata.get("extras_edited", 0) + 1)
      if progress is True and current["progress_updated"] > self["progress_updated"]: raw.update(merge_progress(progress_of(self), progress_of(current)))
      if isinstance(progress, dict): validate_snapshot(progress)
      if isinstance(progress, dict) or progress is False and changes is None and current["progress_updated"] > self["progress_updated"]:
        source = dict(progress, progress_updated=progress["updated"]) if isinstance(progress, dict) and progress["updated"] >= current["progress_updated"] else current
        raw.update({key: deepcopy(source[key]) for key in (*DEFAULT_PROGRESS, *SETTINGS) if source.get(key) is not None})
      raw["tracking"] = rename(raw["tracking"])
      removed = edited(metadata).keys() - {q["id"] for q in raw["questions"]}
      previous = max(snapshot["progress_updated"] for snapshot in (raw, self, current))
      raw["progress_updated"] = max(clock(), previous + 1) if progress is True or renamed or raw["tracking"].keys() & removed else previous
      for key in removed: raw["tracking"].pop(key, None)
      updated = Store(raw, current)
      write_database(self.path, updated)
      self.clear()
      self.update(updated)
      self.revision, self.version = updated.revision, version_of(self.path)

# What a valid answer or skip looks like in each list of a question's record.
def has_text(*keys): return lambda item: isinstance(item, dict) and all(isinstance(item.get(key), str) for key in keys)
EVENTS = {"wrong": has_text("at", "answer"), "correct": has_text("at"), "skipped": lambda item: isinstance(item, str)}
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
      and all(list_of(track.get(field, []), valid) for field, valid in EVENTS.items())
      for qid, track in row["tracking"].items()), "Invalid progress tracking.")

def is_reset(row): return list_of(row, lambda at: type(at) is int and at >= 0) and len(row) == 2
def read_resets(value):
  return {field: list(row) for field, row in (value if isinstance(value, dict) else {}).items() if field in ("wrong", "correct", "guess", "skipped", "viewed", "exams") and is_reset(row)}

def mark_reset(data, field): data["resets"] = {**read_resets(data.get("resets")), field: [clock()] * 2}

def read_scores(value):
  """Keep the mock exam scores that are valid, oldest first."""
  numbers = (("total", 1, 500), ("right", 0, 500), ("pass", 1, 100), ("seconds", 0, 9007199254740991))
  rows = [row for row in (value if isinstance(value, list) else []) if isinstance(row, dict) and valid_time(row.get("at"))
    and all(type(row.get(key)) is int and low <= row[key] <= high for key, low, high in numbers) and row["right"] <= row["total"]]
  return [row for _, row in sorted({row["at"]: row for row in sorted(rows, key=canon)}.items())]

def progress_of(data):
  included, excluded = load_filters(data)
  return {"updated": data["progress_updated"], "tracking": data["tracking"], "filters": {"included": sorted(map(list, included)), "excluded": sorted(map(list, excluded))}, **{key: data[key] for key in SETTINGS if data.get(key)}}

def unanswered(row): return not row.get("wrong") and not row.get("correct")
def merge_progress(own, remote):
  """Pool the answers of two snapshots. Filters and schedule settings come from whichever changed them last."""
  resets = read_resets(own.get("resets"))
  for field, row in read_resets(remote.get("resets")).items():
    if field not in resets or row > resets[field]: resets[field] = row
  def kept(field, at, own=None):
    try: return all(read_time(at) > reset[1] for reset in (resets.get(field), own) if reset)
    except ValueError: return True
  tracking = {}
  for key in own["tracking"] | remote["tracking"]:
    a, b = own["tracking"].get(key, {}), remote["tracking"].get(key, {})
    reset = max((row["reset"] for row in (a, b) if is_reset(row.get("reset"))), default=None)  # Of a question that was made new again.
    events = {field: [event for event in (a.get(field) or []) + (b.get(field) or []) if kept(field, event if field == "skipped" else event["at"], reset) and not (field == "correct" and event.get("guess") and not kept("guess", event["at"]))] for field in ("wrong", "correct", "skipped")}
    rights = {}
    for event in events["correct"]:
      if not rights.get(event["at"], {}).get("guess"): rights[event["at"]] = event
    fields = {
      "viewed": min((at for at in (a.get("viewed"), b.get("viewed")) if at and kept("viewed", at, reset)), default=None),
      "wrong": [event for _, event in sorted({(event["at"], event["answer"]): event for event in events["wrong"]}.items())],
      "correct": [event for _, event in sorted(rights.items())],
      "skipped": sorted(set(events["skipped"])), "reset": reset}
    row = {field: value for field, value in {**b, **a, **fields}.items() if value}
    if 'skipped' in resets and unanswered(row) and valid_time(row.get('viewed')) and read_time(row['viewed']) <= resets['skipped'][1]:
      later = [at for at in (a.get('viewed'), b.get('viewed')) if valid_time(at) and read_time(at) > resets['skipped'][1]]
      if later: row['viewed'] = min(later)
      else: del row['viewed']
    if row: tracking[key] = row
  def pick(a, b, key): return own if a > b or a == b and wins(own[key], remote[key]) else remote  # The same one on every device.
  filters = pick(own.get("filters_updated") or 0, remote.get("filters_updated") or 0, "filters")
  a, b = own.get("study"), remote.get("study")
  a, b = (study if isinstance(study, dict) else None for study in (a, b))
  study = a if not b else b if not a else pick(a.get("updated") or 0, b.get("updated") or 0, "study")["study"]
  merged = {"tracking": tracking, "filters": filters["filters"], "filters_updated": filters.get("filters_updated") or 0, "resets": resets,
    "exams": [row for row in read_scores(read_scores(remote.get("exams")) + read_scores(own.get("exams"))) if kept("exams", row["at"])]}
  return {**merged, "study": study} if study else merged

# ---- Sync. The same rows, groups and rules as in the web app, so both make the same data. ----
# Everything is cut into rows: one for each deck, question, picture, tag, answered question and device. A row is kept as the text of its key and of its value.
SYNC_STATE = Path(__file__).with_name("practice.sync")  # What this device last saw on the relays.
BACKUP_RELAYS = "wss://relay.nostr.net wss://relay.snort.social wss://nostr.oxtr.dev"  # They stand in while the usual one doesn't answer.
DEFAULT_RELAY, ACCOUNT_LABEL, CODE_MINUTES = "wss://relay.primal.net", "c7a6ebc3a6d2385cc4ce558be97ef7ba", 10
GROUP_LIMIT, BIG_ROW = 48000, 8000
SYNCING, HANDS = threading.RLock(), threading.Lock()  # One sync at a time, and none while you are editing.

@lru_cache(maxsize=None)
def name_order(name): return (0, int(name), b"") if re.fullmatch("0|[1-9][0-9]{0,8}", name) else (1, 0, name.encode("utf-16-be", "surrogatepass"))
def tidy(value):
  """A value the way JavaScript writes it: names in order, with numbers first, and 1.0 as 1."""
  if isinstance(value, dict): return {name: tidy(value[name]) for name in sorted(value, key=name_order)}
  if isinstance(value, list): return [tidy(item) for item in value]
  return int(value) if isinstance(value, float) and value.is_integer() else value
def compact(value): return json.dumps(value, ensure_ascii=False, separators=(",", ":"))
def canon(value): return compact(tidy(value))
def wins(a, b): return canon(a).encode("utf-16-be", "surrogatepass") >= canon(b).encode("utf-16-be", "surrogatepass")  # Of two versions, the same one on every device.
def width(text): return len(text) if text.isascii() else len(text.encode("utf-16-be", "surrogatepass")) // 2
def checksum(text):
  a, b = 5381, 52711
  for unit in array("H", text.encode("utf-16-" + ("le" if sys.byteorder == "little" else "be"), "surrogatepass")): a, b = a * 33 & 0xffffffff ^ unit, b * 31 & 0xffffffff ^ unit
  return a, b
def text_id(text): return "".join(f"{number:08x}" for salt in "ab" for number in checksum(salt + text))
@lru_cache(maxsize=None)
def spread(key):
  number = checksum(key)[1]
  for shift, factor in ((15, 0x2c1b3c6d), (12, 0x297a2d39)): number = (number ^ number >> shift) * factor & 0xffffffff
  return number ^ number >> 15
def row_key(kind, deck="", key=""): return compact([kind, deck, key])
def pack(text): return base64.b64encode(gzip.compress(text.encode("utf-8", "surrogatepass"))).decode()
def unpack(text): return json.loads(gzip.decompress(base64.b64decode(text, validate=True)))

class Moved(ValueError): """This device no longer belongs to the others."""
class TooLarge(ValueError): pass

def read_memory():
  memory = {"device": uuid4().hex, "devices": {}, "groups": 1, "newest": 0, "seen": {}, "waiting": {}, "checked": 0, "partly": False, "spared": False, "pictures": {}}
  with suppress(OSError, ValueError): memory.update(json.loads(SYNC_STATE.read_text(encoding="utf-8")))
  return memory
def keep_memory(memory):
  with suppress(OSError): write_file(SYNC_STATE, compact(memory) + "\n")
def device_name(): return "Terminal on " + {"Darwin": "Mac"}.get(name := platform.system(), name or "a device")
def other_devices(memory): return sorted(((identity, row) for identity, row in memory["devices"].items() if identity != memory["device"] and not row.get("out") and row["at"] > clock() - 90 * DAY), key=lambda item: -item[1]["at"])

PICTURES = {}  # Pictures by ID, since many questions can share one.
def picture_id(src, memory):
  known = hashlib.sha1(src.encode()).hexdigest()
  if known not in memory["pictures"]: memory["pictures"][known] = text_id(src)  # This takes a moment, so it is remembered.
  PICTURES[memory["pictures"][known]] = src
  return memory["pictures"][known]
def map_pictures(q, change):
  if not question_pictures(q): return q
  return {**q, **({"image": change(q["image"])} if q.get("image") else {}), **({"images": list(map(change, q["images"]))} if q.get("images") else {}), **({"choiceImages": [image and change(image) for image in q["choiceImages"]]} if q.get("choiceImages") else {})}
def lacks_picture(q): return any(image["src"][:1] == "#" and image["src"][1:] not in PICTURES for image in question_pictures(q))
def extras_of(metadata): return {key: value for key, value in metadata.items() if key not in ("deck", "title", "base", "sync_edits", "tag_definitions") and not (key == "manual" and (value or {}).get("edited"))}

CONTENT, SHELF = {}, {}  # Rows made before, by deck and by file.
def deck_rows(identity, data, memory):
  """A deck as rows. Its questions rarely change, so their rows are only made again after an edit."""
  metadata, versions = data["metadata"], {"questions": {}, "tags": {}, **data["metadata"].get("sync_edits", {})}
  if CONTENT.get(identity, (None,))[0] != data.revision:
    rows, definitions = {}, metadata.get("tag_definitions") or {}
    questions = {q["id"]: q for q in data.questions}
    for key in versions["questions"].keys() | questions.keys():
      q = questions.get(key)
      for image in question_pictures(q): rows[row_key("picture", identity, picture_id(image["src"], memory))] = compact(image["src"])
      rows[row_key("question", identity, key)] = canon([versions["questions"].get(key), q and map_pictures(q, lambda image: {**image, "src": "#" + picture_id(image["src"], memory)})])
    for key in versions["tags"].keys() | definitions.keys(): rows[row_key("tag", identity, key)] = canon([versions["tags"].get(key), definitions.get(key)])
    CONTENT[identity] = data.revision, rows
  rows, progress = dict(CONTENT[identity][1]), merge_progress({**progress_of(data), "resets": {}}, {"tracking": {}, "filters": data["filters"], "updated": 0})
  for key, track in progress["tracking"].items():
    row = {"viewed": track.get("viewed"), "wrong": [{"at": event["at"], "answer": event["answer"]} for event in track.get("wrong", [])], "correct": [{"at": event["at"], **({"guess": event["guess"]} if event.get("guess") else {})} for event in track.get("correct", [])], "skipped": track.get("skipped"), "reset": track.get("reset")}
    if row := {field: value for field, value in row.items() if value}: rows[row_key("answers", identity, key)] = canon(row)
  pairs = {key: list(map(compact, data["filters"][key])) for key in ("included", "excluded")}
  pairs["included"] = [pair for pair in pairs["included"] if pair not in pairs["excluded"]]
  extras, study, manual, resets = extras_of(metadata), data.get("study"), metadata.get("manual") or {}, read_resets(data.get("resets"))
  info = {"filters": {key: [json.loads(pair) for pair in sorted(rows_, key=name_order)] for key, rows_ in pairs.items()}, "filters_updated": data.get("filters_updated") or 0, "resets": resets, "exams": progress["exams"],
    **({"study": study} if study else {}), **({"manual": manual} if manual.get("edited") else {}), **({"extras": extras} if extras else {})}
  if info["filters_updated"] or resets or progress["exams"] or info.keys() & {"study", "manual", "extras"}: rows[row_key("info", identity)] = canon(info)
  return rows

def own_rows(memory):
  rows, files = {}, {identity: path for path, identity in deck_files().items() if identity}
  known = known_decks()
  if fresh := {identity: {"name": deck_title(path), "updated": clock()} for identity, path in files.items() if known.get(identity, {}).get("deleted", identity not in known)}: save_ui(decks=(known := {**known, **fresh}))
  for identity, deck in known.items():
    rows[row_key("deck", identity)] = canon(deck)
    if path := files.get(identity):
      version = version_of(path)
      if SHELF.get(path, (None,))[0] != version:
        with locked(path): data, version = Store(read_json(path)), version_of(path)
        SHELF[path] = version, deck_rows(identity, data, memory)
      rows.update(SHELF[path][1])
  return {**rows, **{row_key("device", identity): canon(device) for identity, device in memory["devices"].items()}}

def valid_deck(row): return isinstance(row, dict) and isinstance(row.get("name"), str) and type(row.get("updated")) is int and row["updated"] >= 0
def is_usable(key, value):
  """A row from another version of the app may be something this one can't use. It stays on the relay as it is."""
  with suppress(Exception):
    kind, identity, name = json.loads(key)
    if not hex32(identity): return False
    if kind == "deck": return valid_deck(value)
    if kind == "device": return isinstance(value["name"], str) and type(value["at"]) is int
    if kind == "picture": return valid_picture({"src": value})
    if kind == "answers":
      validate_snapshot({"updated": 0, "tracking": {name: value}, "filters": DEFAULT_PROGRESS["filters"]})
      return True
    if kind == "info": return valid_filters(value["filters"]) and all(isinstance(value.get(key, {}), dict) for key in ("study", "extras", "manual"))
    version, content = value
    if kind not in ("question", "tag") or version is not None and not valid_stamp(version): return False
    if kind == "tag": return content is None or isinstance(content, str)
    if content is not None: validate(map_pictures(content, lambda image: {**image, "src": "data:image/png;,"} if image["src"][:1] == "#" else image), allow_blank_tags=True)
    return content is None or content["id"] == name
  return False

def same_questions(own, theirs):
  known = {q["id"]: q["question"] for q in own}
  return sum(known.get(q["id"]) == q["question"] for q in theirs) * 2 > min(len(known), len(theirs))
def adopt(identity, questions):
  """A deck from before decks had IDs takes the ID of the same deck elsewhere. Only the open deck does, so backups in this folder stay out of it."""
  if deck_files().get(BANK) or is_demo(BANK) or not BANK.exists(): return False
  data = Store()
  if not same_questions(data.questions, questions): return False
  name_deck(BANK, identity)
  return True
def name_deck(path, identity):
  with locked(path):
    raw = read_json(path)
    raw.setdefault("metadata", {})["deck"] = identity
    write_database(path, Store(raw))
def settle_id():
  """Give the open deck an ID if it has none, since nobody else has this deck yet."""
  if BANK.exists() and not is_demo(BANK) and not deck_files().get(BANK): name_deck(BANK, questions_id(Store().questions))
def questions_id(questions): return text_id("\n".join(sorted((q["id"] for q in questions), key=name_order)))

def join_deck(own, part):
  """Combine a deck with the rows of another device. The newest edit of each question wins, and what only one side has stays."""
  raw, metadata = {**own}, deepcopy(own["metadata"])
  versions = metadata["sync_edits"] = {"questions": {}, "tags": {}, **metadata.get("sync_edits", {})}
  tables = {"question": {q["id"]: q for q in own.questions}, "tag": metadata.setdefault("tag_definitions", {})}
  for (kind, key), (version, content) in part["content"].items():
    rows, stamps = tables[kind], versions[kind + "s"]
    if version:
      if key in stamps and rank(version) <= rank(stamps[key]): continue
      stamps[key] = version
      if content is None: rows.pop(key, None)
      else: rows[key] = content
    elif content is not None and key not in stamps and (key not in rows or rows[key] != content and not wins(rows[key], content)): rows[key] = content
  mine, theirs = extras_of(metadata), {**(part["info"].get("extras") or {})}
  if (metadata.get("manual") or {}).get("edited"): theirs.pop("manual", None)
  if theirs and not (mine and ((mine.get("extras_edited") or 0) - (theirs.get("extras_edited") or 0) or (1 if wins(mine, theirs) else -1)) > 0): metadata = {**{key: value for key, value in metadata.items() if key not in mine}, **theirs}
  manual = part["info"].get("manual") or {}
  if (manual.get("edited") or 0) > ((metadata.get("manual") or {}).get("edited") or 0): metadata["manual"] = manual
  raw.update(merge_progress(progress_of(own), {"updated": 0, "tracking": part["tracking"], **{"filters": own["filters"], **{key: part["info"][key] for key in ("filters", *SETTINGS) if key in part["info"]}}}))
  raw["questions"], raw["metadata"] = list(tables["question"].values()), metadata
  for key in versions["questions"].keys() - tables["question"].keys(): raw["tracking"].pop(key, None)
  raw["progress_updated"] = max(clock(), own["progress_updated"] + 1)  # So an open quiz notices.
  return raw

def take_rows(lists, memory, joining=False):
  """Join rows from elsewhere with what is here. Returns whether that changed anything here."""
  before = own_rows(memory)
  layers = []  # The same row can come twice for a moment, when the number of groups has just grown.
  for key, text in (item for rows in lists for item in rows.items()):
    if not is_usable(key, value := json.loads(text)): continue
    layer = next((layer for layer in layers if key not in layer), None)
    if layer is None: layers.append(layer := {})
    layer[key] = value
  rows = [(*json.loads(key), value) for layer in layers for key, value in layer.items()]
  listed, known = {}, known_decks()
  for kind, identity, _, value in rows:
    if kind == "picture": picture_id(value, memory)
    elif kind == "deck":
      row = {"name": value["name"].strip()[:80], "updated": value["updated"], **({"deleted": True} if value.get("deleted") is True else {})}
      old = listed.get(identity)
      if not old or row["updated"] > old["updated"] or row["updated"] == old["updated"] and wins(row, old): listed[identity] = row
    elif kind == "device":
      old = memory["devices"].get(identity)
      if not old or value["at"] > old["at"] or value.get("out") and not old.get("out"): memory["devices"][identity] = {"name": value["name"][:60], "at": max(value["at"], old["at"] if old else 0), **({"out": True} if value.get("out") or old and old.get("out") else {})}
  if memory["devices"].get(memory["device"], {}).get("out"):
    memory["device"] = uuid4().hex
    raise Moved("This device was removed. " + ("Get a new code to join again." if sync_settings()["method"] == "code" else "Sign in to join again."))
  for identity in listed.keys() - known.keys(): adopt(identity, [value[1] for kind, deck, _, value in rows if kind == "question" and deck == identity and value[1]])
  files = {identity: path for path, identity in deck_files().items() if identity}
  if joining:
    # A device that joins keeps its decks with answers, even if the others deleted them before, and what it deleted itself comes back if the others use it.
    for identity, deck in list(listed.items()):
      if deck.get("deleted") and identity in files and any(not unanswered(row) for row in read_deck(files[identity])["tracking"].values()): known[identity] = {"name": known.get(identity, deck)["name"], "updated": max(clock(), listed.pop(identity)["updated"] + 1)}
      elif not deck.get("deleted") and known.get(identity, {}).get("deleted"): del known[identity]
  for identity, deck in listed.items():
    if deck["updated"] > known.get(identity, {}).get("updated", -1) or deck["updated"] == known[identity]["updated"] and not wins(known[identity], deck): known[identity] = deck
  save_ui(decks=known)
  for identity in files.keys() & {identity for identity, deck in known.items() if deck.get("deleted")}: remove_file(files[identity])
  for layer in layers:
    parts = {identity: {"content": {}, "tracking": {}, "info": {}} for identity in listed if not known[identity].get("deleted")}
    for key, value in layer.items():
      kind, identity, name = json.loads(key)
      if kind in ("deck", "device", "picture") or known.get(identity, {"deleted": True}).get("deleted") or kind == "question" and lacks_picture(value[1]): continue
      part = parts.setdefault(identity, {"content": {}, "tracking": {}, "info": {}})
      if kind == "answers": part["tracking"][name] = value
      elif kind == "info": part["info"] = value
      else: part["content"][kind, name] = value[0], value[1] and map_pictures(value[1], lambda image: {**image, "src": PICTURES.get(image["src"][1:], image["src"])}) if kind == "question" else value[1]
    for identity, part in parts.items():
      path = next((path for path, deck in deck_files().items() if deck == identity), None)
      if not path: write_deck(path := new_file(known[identity]["name"]), {"metadata": {"title": known[identity]["name"], "deck": identity}, "questions": []})
      if not any(part.values()): continue
      with locked(path):
        own = Store(read_json(path))
        joined = Store(join_deck(own, part))
        if deck_rows(identity, joined, memory) != deck_rows(identity, own, memory): write_database(path, joined)
  return own_rows(memory) != before

def new_file(name):
  name = deck_name(name) or "Deck"
  return next(path for number in count(1) if not (path := files_folder() / f"{name}{f' {number}' if number > 1 else ''}.json").exists())
def write_deck(path, raw):
  with locked(path): write_database(path, Store(raw))
def remove_file(path):
  """Another device deleted this deck. If it is open here, open another one."""
  global BANK
  if path == BANK: BANK = next((other for other, identity in deck_files().items() if other != path), None) or new_file("My deck")
  if not BANK.exists(): write_deck(BANK, {"metadata": {"title": "My deck", "deck": uuid4().hex}, "questions": []})
  patiently(Path.unlink, path)

class Owner:
  """A key that signs and encrypts. Its labels mean nothing to anyone who doesn't have it."""
  def __init__(self, key):
    from nostr_sdk import Keys
    self.keys, self.secret = Keys.parse(key), bytes.fromhex(Keys.parse(key).secret_key().to_hex())
    self.public_key = self.keys.public_key()
    self.pubkey = self.public_key.to_hex()
  def label(self, name): return hmac.new(self.secret, name.encode(), "sha256").hexdigest()
  def sign(self, kind, content, tags, created):
    from nostr_sdk import EventBuilder, Kind, Tag, Timestamp
    return json.loads(EventBuilder(Kind(kind), content).tags(list(map(Tag.parse, tags))).custom_created_at(Timestamp.from_secs(created)).finalize(self.keys).as_json())
  def seal(self, label, text, created, *tags, kind=30078):
    text = f'{text[:-1]}{"," * (text != "{}")}"made":{created}}}'  # Inside, a relay can't change it.
    if len(packed := pack(text)) > 65535: raise TooLarge("Something is too large to sync. Shorten its text or remove a picture.")
    return self.sign(kind, self.keys.nip44_encrypt(self.public_key, packed), [["d", label], *tags], created)
  def open(self, event): return unpack(self.keys.nip44_decrypt(self.public_key, event["content"]))

def label_of(event): return next((tag[1] for tag in event["tags"] if tag[0] == "d" and len(tag) > 1), "")
def newest_of(events):
  newest = {}
  for event in events:
    old = newest.get(label_of(event))
    if not old or (event["created_at"], old["id"]) > (old["created_at"], event["id"]): newest[label_of(event)] = event
  return newest
def valid_relay(url): return bool(re.match(r"wss://[^/\s]+|ws://(localhost|127\.0\.0\.1)[:/]", url))
def relay_urls(text):
  urls = list(dict.fromkeys(url.rstrip("/") + ("/" if url.count("/") > 2 else "") for url in re.split(r"[\s,]+", text.strip()) if url))
  require(urls and all(map(valid_relay, urls)), "Use a wss:// relay URL.")
  return urls

PDF_KIND, PIECE_SIZE, PIECES_AT_ONCE = 20078, 29000, 8  # PDFs go in small pieces, as messages that a relay passes on and doesn't keep. The same in the web app.
class Line:
  """A connection to one or more relays. Each holds everything, so one can fail."""
  def __init__(self, text, spare=False):
    from websockets.sync.client import connect
    self.urls, self.spare, self.heard, self.pdf, self.known, self.made = relay_urls(text), spare, [], [], set(), time.monotonic()
    def reach(url):
      with suppress(Exception): return connect(url, open_timeout=8, close_timeout=2, max_size=8 * 1024 * 1024).__enter__()
    self.sockets = list(filter(None, self.together(reach, self.urls)))
    require(self.sockets, "Cannot reach the relay")
  @staticmethod
  def together(action, items):
    if len(items) < 2: return list(map(action, items))
    with ThreadPoolExecutor(len(items)) as pool: return list(pool.map(action, items))
  def all(self): return not self.spare and len(self.sockets) == len(self.urls)
  def fit(self): return self.sockets and (self.all() or time.monotonic() - self.made < 60)  # One that is missing is tried again after a minute.
  def close(self):
    for socket in self.sockets:
      with suppress(Exception): socket.close()
    self.sockets = []
  def drop(self, socket):
    if socket in self.sockets: self.sockets.remove(socket)
    with suppress(Exception): socket.close()
  def packet(self, socket, timeout):
    packet = None
    with suppress(ValueError): packet = json.loads(socket.recv(timeout=timeout))
    if isinstance(packet, list) and packet[:2] == ["EVENT", "live"] and packet[2]["id"] not in self.known and packet[2]["id"] not in SENT: self.heard.append(packet[2])
    if isinstance(packet, list) and packet[:2] == ["EVENT", "pdf"]: self.pdf.append(packet[2])
    return packet if isinstance(packet, list) else []
  def ask(self, socket, message, finish):
    """Send something and read until the relay has answered it."""
    events, name = [], message[1]["id"] if finish == "OK" else message[1]
    socket.send(compact(message))
    end = time.monotonic() + 30
    while time.monotonic() < end:
      packet = self.packet(socket, max(.1, end - time.monotonic()))
      if packet[1:2] != [name]: continue
      if packet[0] == "EVENT": events.append(packet[2])
      elif packet[0] == "CLOSED": raise ValueError("The relay stopped: " + str(packet[2:] and packet[2]))
      elif packet[0] == finish:
        if finish == "EOSE": socket.send(compact(["CLOSE", name]))
        return events if finish == "EOSE" else packet
    raise TimeoutError
  def read(self, socket, owner, wanted):
    """A relay sends only so many events at once, so ask for older ones until it has no more."""
    from nostr_sdk import Event
    events, until, again = {}, None, 0
    while again < 2:
      page, size = self.ask(socket, ["REQ", uuid4().hex, {"kinds": [30078], "limit": 500, "authors": [owner.pubkey], **wanted, **({"until": until} if until else {})}], "EOSE"), len(events)
      events.update((event["id"], event) for event in page if event["kind"] == 30078 and event["pubkey"] == owner.pubkey and event["id"] not in events and Event.from_json(json.dumps(event)).verify())
      if len(page) < 10: break  # No relay stops this early.
      oldest, again = min(event["created_at"] for event in page), 0 if len(events) > size else again + 1
      until = oldest - 1 if again else oldest
    return list(events.values())
  def each(self, action):
    def run(socket):
      try: return socket, action(socket)
      except ValueError as error: return socket, error
      except Exception:
        self.drop(socket)
        return socket, ValueError("The relay disconnected")
    return self.together(run, list(self.sockets))
  def get(self, owner, heal=False, **wanted):
    """The newest event at each label. With `heal`, a relay that missed some gets them from the others."""
    results = self.each(lambda socket: self.read(socket, owner, {"#" + key if key in "dt" else key: value for key, value in wanted.items()}))
    good = [(socket, events) for socket, events in results if isinstance(events, list)]
    if not good: raise results[0][1] if results else ValueError("The relay disconnected")
    newest = newest_of(event for _, events in good for event in events)
    for socket, events in good if heal and len(good) > 1 else []:
      has = newest_of(events)
      for label, event in newest.items():
        if has.get(label, {}).get("id") != event["id"]:
          with suppress(Exception): self.ask(socket, ["EVENT", event], "OK")
    return newest, not self.spare and len(good) == len(self.urls)
  def send(self, event):
    def put(socket):
      for wait in (1, 2, 4, 8, 0):
        _, _, taken, why = [*self.ask(socket, ["EVENT", event], "OK"), ""][:4]
        if taken: return True
        if not wait or not re.search("rate|slow down|too (fast|many)", str(why), re.I): raise ValueError("This device’s clock is wrong" if re.search("created_at|future|timestamp", str(why), re.I) else f"The relay refused: {why}")
        time.sleep(wait)
    results = self.each(put)
    if not any(result is True for _, result in results): raise results[0][1] if results else ValueError("The relay disconnected")
  def send_all(self, events):
    """Send several at once. Returns for each whether a relay took it, or why not."""
    def put(socket):
      answers, waiting = {}, {event["id"] for event in events}
      for event in events: socket.send(compact(["EVENT", event]))
      while waiting:
        packet = self.packet(socket, 30)
        if packet[:1] == ["OK"] and packet[1] in waiting:
          waiting.discard(packet[1])
          answers[packet[1]] = True if packet[2] else str(packet[3:] and packet[3])
      return answers
    results = [answers for _, answers in self.each(put) if isinstance(answers, dict)]
    require(results, "The relay disconnected")
    return [True if any(answers[event["id"]] is True for answers in results) else results[0][event["id"]] for event in events]
  def listen(self, owner, since, known):
    self.known = known
    for socket in self.sockets:
      with suppress(Exception): socket.send(compact(["REQ", "live", {"kinds": [30078], "authors": [owner.pubkey], "#t": [owner.label("rows")], "since": since}]))
      with suppress(Exception): socket.send(compact(["REQ", "pdf", {"kinds": [PDF_KIND], "authors": [owner.pubkey], "#d": [owner.label("pdf")], "since": int(time.time()) - 30}]))
  def wait(self, seconds):
    """Wait for news, and take all that is there."""
    end, more = time.monotonic() + seconds, False
    while self.sockets and (more or not self.heard and not self.pdf and time.monotonic() < end):
      more = False
      for socket in list(self.sockets):
        try:
          self.packet(socket, 0 if self.heard else seconds / len(self.sockets))
          more = True
        except TimeoutError: pass
        except Exception: self.drop(socket)

READ, SENT = {}, set()  # The rows of the events read or sent lately, by label, and what this device sent.
def group_rows(rows, memory):
  """Rows are spread over groups by their key. The number of groups only grows, and all devices use the largest they have seen, so they agree on where a row belongs."""
  sizes = {key: width(key) + width(text) for key, text in rows.items()}
  alone = {key for key, size in sizes.items() if size > BIG_ROW or key.startswith('["picture"')}
  small = {key: size for key, size in sizes.items() if key not in alone}
  while memory["groups"] < 4096:
    totals = Counter()
    for key, size in small.items(): totals[spread(key) % memory["groups"]] += size
    if sum(small.values()) / memory["groups"] <= 20000 and max(totals.values(), default=0) <= GROUP_LIMIT: break
    memory["groups"] *= 2
  groups = defaultdict(dict)
  for key in sorted(rows, key=name_order): groups["row " + key if key in alone else f"group {spread(key) % memory['groups']}"][key] = rows[key]
  return groups
def sum_of(rows): return hashlib.sha1("\n".join(key + text for key, text in sorted(rows.items())).encode("utf-8", "surrogatepass")).hexdigest() if rows else ""

def is_foreign(key, text, rows):
  """What stays in a group on the relay though it isn't here: rows this version can't read or place yet."""
  value = json.loads(text)
  if not is_usable(key, value): return True
  kind, identity, _ = json.loads(key)
  if kind == "device": return value["at"] > clock() - 90 * DAY and key not in rows
  deck = known_decks().get(identity)
  if not deck: return True
  return not deck.get("deleted") and key not in rows and (kind == "picture" or kind in ("question", "tag") and (value[0] is None or kind == "question" and lacks_picture(value[1])))

def join_events(owner, events, memory, again=False):
  read = []
  for number, (label, event) in enumerate(events, 1):
    SYNCER.step = "Receiving", number, len(events)
    identity, at, _ = memory["seen"].get(label, ("", 0, None))
    if (not again or READ.get(label, ("",))[0] == identity) if identity == event["id"] else event["id"] in SENT: continue
    late = event["created_at"] < at or event["created_at"] == at and event["id"] > identity  # Sent before what is there now, by a device that didn't know of that yet. Its rows still count.
    try: content = owner.open(event)
    except Exception:
      if not late: saw(label, event, {}, memory)  # Nobody else can write with this key, so this is damage. It gets replaced.
      continue
    if not isinstance(content, dict): continue
    if content.get("moved"): raise Moved("The sync key was changed on another device. " + ("Get a new code from it." if sync_settings()["method"] == "code" else "Sign in again."))
    if type(content.get("groups")) is int and 1 <= content["groups"] <= 4096: memory["groups"] = max(memory["groups"], content["groups"])
    read.append((label, event, late, {row[0]: canon(row[1]) for row in content.get("rows") or [] if isinstance(row, list) and len(row) == 2 and isinstance(row[0], str)}))
  changed = bool(read) and take_rows([rows for *_, rows in read], memory, not memory["newest"])
  known = what_is_known()
  for label, event, late, rows in read:
    if late: continue
    saw(label, event, rows, memory)
    # Rows of a deck that hasn't come yet, or questions without their picture, are read again once more is known.
    waits = False
    for key, text in rows.items():
      with suppress(Exception):
        kind, identity, _ = json.loads(key)
        waits |= hex32(identity) and kind not in ("deck", "device") and (identity not in known_decks() or kind == "question" and lacks_picture(json.loads(text)[1]))
    if waits: memory["waiting"][label] = known
    else: memory["waiting"].pop(label, None)
  return changed
def what_is_known(): return ",".join(sorted(known_decks())) + str(len(PICTURES))
def saw(label, event, rows, memory):
  READ[label] = event["id"], rows
  memory["seen"][label] = [event["id"], event["created_at"], None]
  memory["newest"] = max(memory["newest"], event["created_at"])

def sync_once(line, fresh=True):
  """Read what is new, join it, then send each group that says something else here than there. Returns whether anything was received and how much was sent."""
  with SYNCING, FileLock(SYNC_STATE.with_suffix(".lock"), timeout=10):
    memory, owner = read_memory(), Owner(keyring_value("key"))
    try: return sync_rows(line, owner, memory, fresh)
    except Moved:
      forget_key(memory)
      raise
    finally:
      keep_memory(memory)
      SYNCER.step = "", 0, 0
def sync_rows(line, owner, memory, fresh):
  mark, received, sent = owner.label("rows"), False, 0
  full = not memory["newest"] or clock() - memory["checked"] > 7 * DAY or memory["partly"] and line.all()
  require(memory["newest"] or not line.spare, "Cannot reach the relay")  # The others don't have it all.
  def say_device(after):
    if clock() - memory["devices"].get(memory["device"], {}).get("at", 0) > after: memory["devices"][memory["device"]] = {"name": device_name(), "at": clock()}
  say_device(6 * 60 * MINUTE)  # Four times a day, or when there is something to send anyway.
  if full or fresh:
    newest, sure = line.get(owner, True, t=[mark], **({} if full else {"since": memory["newest"] - 600}))
    if not full and not newest and not line.spare:  # Not even the last one is there, so the relay lost things.
      full = True
      newest, sure = line.get(owner, True, t=[mark])
    if full and sure:  # What a relay lost is sent again.
      for label, (identity, at, _) in list(memory["seen"].items()):
        if identity and newest.get(label, {}).get("created_at", -1) < at:
          del memory["seen"][label]
          READ.pop(label, None)
    received = join_events(owner, newest.items(), memory)
    if full: memory.update(checked=clock(), partly=memory["partly"] and not sure)
  elif line.heard:
    events, line.heard = [event for event in line.heard if event.get("pubkey") == owner.pubkey], []
    received = join_events(owner, [(label_of(event), event) for event in sorted(events, key=lambda event: event["created_at"])], memory)
  settle_id()
  for attempt in range(8):
    require(sent or received or attempt < 7, "Other devices are syncing a lot. Trying again soon")
    known = what_is_known()
    for label, then in list(memory["waiting"].items()):
      if then != known:
        del memory["waiting"][label]
        READ.pop(label, None)
        memory["seen"][label] = ["", 0, None]
    rows = own_rows(memory)
    names = {owner.label(name): group for name, group in group_rows(rows, memory).items()}
    due = [label for label in dict.fromkeys([*names, *memory["seen"]]) if memory["seen"].get(label, (0, 0, None))[2] != sum_of(names.get(label))]
    if not due: break
    # To change one, its rows must be known. If another device is faster, this one hears of it or is refused, and joins its rows then.
    unread = [label for label in due if label in memory["seen"] and READ.get(label, (None,))[0] != memory["seen"][label][0]]
    if join_events(owner, [pair for start in range(0, len(unread), 100) for pair in line.get(owner, d=unread[start:start + 100])[0].items()], memory, True):
      received = True
      continue
    # The deck list goes first and pictures next, since other devices need them to place the rest.
    first = lambda label: min((0 if key.startswith('["deck"') else 1 if key.startswith('["picture"') else 2 for key in names.get(label, ())), default=2)
    start = max(memory["newest"], int(time.time()))
    due, number, done = sorted(due, key=first), 0, 0
    batch = []
    def flush():
      nonlocal sent, done
      for (label, mine, event, together), taken in zip(batch, line.send_all([event for _, _, event, _ in batch]) if batch else []):
        if taken is not True:
          if re.search("replaced|newer", taken):  # Another device was faster. The next round joins its rows.
            READ.pop(label, None)
            memory["seen"].setdefault(label, ["", 0, None])
            continue
          line.send(event)  # Slowly, or this says why not.
        sent += 1
        SENT.add(event["id"])
        saw(label, event, together, memory)
        memory.update(partly=memory["partly"] or not line.all(), spared=memory["spared"] or line.spare)  # A relay that is away missed this.
        memory["seen"][label][2] = sum_of(mine)
      done += len(batch)
      batch.clear()
      SYNCER.step = "Sending", done, len(due)
      keep_memory(memory)
    for label in due:
      mine, there = names.get(label, {}), READ.get(label, ("", {}))[1]
      kept = {key: text for key, text in there.items() if is_foreign(key, text, rows)}
      if not any(there.get(key) != text for key, text in mine.items()) and not there.keys() - mine.keys() - kept.keys():
        memory["seen"].setdefault(label, ["", 0, None])[2] = sum_of(mine)
        done += 1
        continue
      if not sent and not batch: say_device(10 * MINUTE)
      if batch and (len(batch) == 64 or first(batch[-1][0]) != first(label)): flush()
      together = {**kept, **mine}
      text = f'{{"groups":{memory["groups"]},"rows":[' + ",".join(f"[{compact(key)},{text}]" for key, text in together.items()) + "]}"
      try: event = owner.seal(label, text, max(start + number // 10, memory["seen"].get(label, (0, 0))[1] + 1), ["t", mark], *([["expiration", str(int(time.time()) + 604800)]] if line.spare else []))
      except TooLarge:
        if len(mine) > 1:
          memory["groups"] *= 2
          break
        memory["seen"][label] = ["", 0, sum_of(mine)]
        continue
      number += 1
      batch.append((label, mine, event, together))
    flush()
  if memory["spared"] and line.all() and not memory["partly"]:  # The usual relay has it all again, so nothing stays with the others. What they don't delete ends in a week.
    memory["spared"] = False
    with suppress(ValueError, OSError), closing(Line(BACKUP_RELAYS, True)) as spare: erase_key(spare, owner.secret.hex())
  return received, sent
# ---- One file with everything: the first deck at the top, so it is also a deck file, then the other decks, the deck list and settings. ----
def titled(path, sources=False):
  data = read_deck(path)
  files = sources and source_texts(data["metadata"])
  return {**pack_pictures(data), "metadata": {**data["metadata"], "title": deck_title(path)}, **({"files": files} if files else {})}
def everything(kept=None, sources=False):
  settle_id()
  files = {path: identity for path, identity in deck_files().items() if identity} or {BANK: ""}
  first, *rest = (titled(path, sources) for path in sorted(files, key=lambda path: path != BANK))
  return {**{key: value for key, value in (kept or {}).items() if key == "settings"}, **first, "decks": rest, "deck_list": {identity: deck for identity, deck in known_decks().items() if identity}}
def decks_in(raw):
  """Every deck in a file, by ID. One without an ID is known by its questions."""
  require(isinstance(raw, dict), "This is not a deck file.")
  others, listed = raw.get("decks") if isinstance(raw.get("decks"), list) else [], raw.get("deck_list") if isinstance(raw.get("deck_list"), dict) else {}
  decks = {}
  for part in ([raw] if raw.get("questions") or not others else []) + others:
    if isinstance(part, dict): keep_sources(part)
    data = Store({key: value for key, value in part.items() if key not in ("decks", "deck_list", "settings")} if isinstance(part, dict) else part)
    identity = data["metadata"].get("deck")
    if data["metadata"].get("demo"): continue
    if not hex32(identity):
      for path, known in deck_files().items():
        if (known or path == BANK) and not is_demo(path) and same_questions(read_deck(path).questions, data.questions):
          if not known: name_deck(path, known := questions_id(read_deck(path).questions))
          identity = known
          break
      else: identity = questions_id(data.questions)
    elif identity not in deck_files().values(): adopt(identity, data.questions)
    decks.setdefault(identity, data)
  return decks, {identity: deck for identity, deck in listed.items() if hex32(identity) and valid_deck(deck)}
def fold_file(path):
  """Join the linked file with the decks here, then write it if it says something else."""
  with SYNCING:
    memory = read_memory()
    for _ in range(5):
      version, raw = version_of(path), read_json(path) if path.stat().st_size else {}
      decks, listed = decks_in(raw) if raw.get("questions") or raw.get("decks") else ({}, {})
      settle_id()
      rows = {row_key("deck", identity): canon(deck) for identity, deck in listed.items()}
      for identity, data in decks.items():
        if listed.get(identity, {}).get("deleted"): continue
        rows.setdefault(row_key("deck", identity), canon(known_decks().get(identity) or {"name": data["metadata"].get("title") or path.stem, "updated": 0}))
        CONTENT.pop(identity, None)
        rows.update(deck_rows(identity, data, memory))
        CONTENT.pop(identity, None)
      received = bool(rows) and take_rows([rows], memory)
      mine = {key: text for key, text in own_rows(memory).items() if not key.startswith('["device"')}
      if mine == rows or not mine: break
      text = to_json(everything(raw)) + "\n"
      if version_of(path) != version: continue  # Another program was faster.
      write_file(path, text)
      break
    keep_memory(memory)
    return received
def load_file(path, replace=False):
  """Bring in every deck of a file. A deck that is here already gets the file's progress added, or replaced with it."""
  global BANK
  try: decks, listed = decks_in(read_json(path))
  except (json.JSONDecodeError, UnicodeDecodeError, TypeError, AttributeError): raise ValueError(f"{path.name} is not a deck file.") from None
  require(decks, "This file holds no decks." )
  added, files = [], {identity: file for file, identity in deck_files().items() if identity}
  for identity, data in decks.items():
    name = listed.get(identity, {}).get("name") or data["metadata"].get("title")
    name = name if name and name != "Practice Test" else path.stem
    if identity in files: load_progress(files[identity], data, replace)
    else:
      data["metadata"].update(deck=identity, title=name)
      write_deck(file := new_file(name), data)
      note_deck(identity, name)
      added.append(file)
  if added and (is_demo(BANK) and not demo_used() or not BANK.exists()): BANK = max(added, key=lambda file: len(read_deck(file).questions))
  return "Loaded. " + ("Your progress was replaced." if replace else "Its progress was added to yours.") + (f" New: {', '.join(map(deck_title, added))}." if added else "")
def load_progress(path, loaded, replace):
  with locked(path):
    data = Store(read_json(path))
    own, new, ids = progress_of(data), progress_of(loaded), {q["id"] for q in data.questions} | {q["id"] for q in loaded.questions}
    new["tracking"] = {key: row for key, row in new["tracking"].items() if key in ids}
    # Loading a file means you want its records back, so an earlier reset that would drop them no longer counts.
    spare = lambda reset, times: [max(clock(), reset[0] + 1), 0] if any(valid_time(at) and read_time(at) <= reset[1] for at in times) else reset
    new["resets"] = {field: spare(reset, times_of(new, field)) for field, reset in read_resets(own.get("resets")).items()}
    for key, row in new["tracking"].items():
      row.pop("reset", None)
      if is_reset(reset := own["tracking"].get(key, {}).get("reset")): row["reset"] = spare(reset, [at for field in ("viewed", *EVENTS) for at in times_of({"tracking": {key: row}}, field)])
    merged = {**new, "exams": read_scores(new.get("exams"))} if replace else {**merge_progress(own, new), **({"study": own["study"]} if own.get("study") else {})}
    rows = deck_rows(None, loaded, read_memory())  # Its questions and edits come along.
    CONTENT.pop(None, None)
    raw = join_deck(data, {"content": {(kind, key): (json.loads(text)[0], ({q["id"]: q for q in loaded.questions} if kind == "question" else loaded.definitions).get(key)) for name, text in rows.items() for kind, _, key in [json.loads(name)] if kind in ("question", "tag")}, "tracking": {}, "info": {}})
    raw.update({key: merged[key] for key in ("tracking", "resets", "exams", "study") if key in merged}, filters=new["filters"], filters_updated=clock())
    write_database(path, Store(raw))

# ---- Setting up ----
def sync_settings():
  """How this device syncs: off, by a device code, by a Nostr account, or by a linked file."""
  state = read_ui()
  if isinstance(state.get("sync"), dict): return {"method": "off", "relay": DEFAULT_RELAY, "file": "", **state["sync"]}
  old = keyring_value("relay")  # From before this version.
  return {"method": "link" if state.get("link") else "nostr" if old else "off", "relay": old or DEFAULT_RELAY, "file": state.get("link") or ""}
def save_sync(**changes): save_ui(sync={**sync_settings(), **changes}, link=None)
KEYS = {}  # What was read from the key store.
def keyring_value(name, value=None, remove=False):
  """What your computer's key store holds for this app. Give a value to keep it there."""
  if value is None and not remove and name in KEYS: return KEYS[name]
  try:
    import keyring
    if value is not None: keyring.set_password("practice", name, value)
    known = keyring.get_password("practice", name) or ""
    if known and remove: keyring.delete_password("practice", name)
    KEYS[name] = "" if remove else known
    return known
  except ImportError: problem = 'Install once: python -m pip install "nostr-sdk==0.45.1" "websockets>=12,<18" "keyring>=24,<26"'
  except keyring.errors.NoKeyringError: problem = "This computer has no key store, which holds the sync key."
  require(value is None, problem)
  return ""
def new_key():
  from nostr_sdk import Keys
  return Keys.generate().secret_key().to_hex()
def use_key(key, memory=None):
  """The sync key, wherever it comes from. Everything seen under another key no longer counts."""
  memory = memory or read_memory()
  if key != keyring_value("key"):
    memory.update({name: value for name, value in {"devices": {}, "groups": 1, "newest": 0, "seen": {}, "waiting": {}, "checked": 0, "partly": False, "spared": False}.items()})
    READ.clear()
  if key: keyring_value("key", key)
  else: keyring_value("key", remove=True)
  keep_memory(memory)
def forget_key(memory): use_key("", memory)

# Codes and keys as text. A code is 16 letters and digits, of which O counts as 0, and I and L as 1.
CODE_LETTERS, KEY_LETTERS = "0123456789ABCDEFGHJKMNPQRSTVWXYZ", "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
CODE = re.compile(r"\s*((?:[\s-]*[a-tv-z\d]){16})(?![a-z\d])(.*)", re.I | re.S)
def code_owner(code):
  key = code
  for _ in range(3000): key = hmac.new(b"practice device code", (key + code).encode(), "sha256").hexdigest()  # Many rounds make guessing slow.
  return Owner(key)
def key_sum(prefix, words):
  total = 1
  for word in [ord(letter) >> 5 for letter in prefix] + [0] + [ord(letter) & 31 for letter in prefix] + words:
    top, total = total >> 25, (total & 0x1ffffff) << 5 ^ word
    for place, part in enumerate((0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3)): total ^= part if top >> place & 1 else 0
  return total
def key_text(prefix, key):
  bits = f"{int(key, 16):0256b}0000"
  words = [int(bits[at:at + 5], 2) for at in range(0, 260, 5)]
  total = key_sum(prefix, words + [0] * 6) ^ 1
  return prefix + "1" + "".join(KEY_LETTERS[word] for word in words + [total >> shift & 31 for shift in range(25, -1, -5)])
def key_from(prefix, text):
  text = text.strip().lower()
  words = [KEY_LETTERS.find(letter) for letter in text[len(prefix) + 1:]]
  if not text.startswith(prefix + "1") or len(words) != 58 or -1 in words or key_sum(prefix, words) != 1: return ""
  return f"{int(''.join(f'{word:05b}' for word in words[:52])[:256], 2):064x}"
def relay_after(relay): return "" if relay == DEFAULT_RELAY else " " + relay
def reach(relay, own=False, failed=False):
  """Connect to the relays. While the usual one doesn't answer, or the last sync with it `failed`, others stand in. A relay of your own has none."""
  try:
    require(not failed, "The relay doesn’t work")
    return Line(relay)
  except ValueError:
    if own or not has_backups(relay): raise
    with suppress(ValueError): return Line(BACKUP_RELAYS, True)
    raise
def has_backups(relay): return relay_urls(relay) == relay_urls(DEFAULT_RELAY)
@contextmanager
def open_line(relay=None, own=False):
  line = reach(relay or sync_settings()["relay"], own)
  try: yield line
  finally: line.close()
def next_stamp(*others): return max(int(time.time()), *(at + 1 for at in others)) if others else int(time.time())
def put_code(line, owner, value, previous=None): line.send(owner.seal(owner.label("key"), compact(value), next_stamp(*([previous["created_at"]] if previous else [])), ["expiration", str(int(time.time()) + CODE_MINUTES * 60)]))
def read_code(line, owner): return line.get(owner, d=[owner.label("key")])[0].get(owner.label("key"))

def add_device():
  """Show a code for the next device, and wait until it was used. The relay holds the sync key under it, encrypted, for ten minutes at most."""
  relay = sync_settings()["relay"]
  code = "".join(secrets.choice(CODE_LETTERS) for _ in range(16))
  text, owner, status = "-".join(code[at:at + 4] for at in range(0, 16, 4)) + relay_after(relay), code_owner(code), ["Connecting…"]
  first = not keyring_value("key")
  key = keyring_value("key") or new_key()
  def wait(stop):
    end, posted, taken = time.monotonic() + CODE_MINUTES * 60, False, None
    while time.monotonic() < end:
      try:
        with open_line(relay) as line:
          while time.monotonic() < end:
            if not posted: put_code(line, owner, {"key": key, "wait": first})
            else:
              taken = read_code(line, owner)
              if taken and not owner.open(taken).get("key"): return use(line, taken)
            posted, status[0] = True, "Waiting for the other device…"
            if stop.wait(1):
              put_code(line, owner, {}, taken)
              return ""
      except (ValueError, OSError) as error:
        status[0] = f"{error}. Trying again…"
        if stop.wait(2): return ""
    return "The code has expired."
  def use(line, taken):
    status[0] = "Device added. Syncing…"
    if first: use_key(key)
    sync_once(line, True)
    if first: put_code(line, owner, {"ready": True}, taken)  # The first time, the other device waits until everything is there.
    return "Device added. Everything now syncs by itself."
  return view("Add a device", [Label(qr_text(text), dont_extend_width=True), Label(text, style="bold"), Label("On the other device, press Sync, then scan or enter this code. It works once."), Label(""), Label(lambda: status[0], style="class:muted")], [("Close", None)], waiting=wait) or ""

def join_device(text):
  """Join with a code from another device, the link that holds it, or a saved sync key."""
  if "#join=" in text: text = unquote(text.split("#join=", 1)[1])
  saved, code = re.match(r"\s*(sync1[a-z\d]{58})(?![a-z\d])(.*)", text, re.I | re.S), CODE.match(text)
  require(not re.match(r"\s*nsec1", text, re.I), "That is an account key. Choose “Nostr account” to sign in with it.")
  require(saved or code, "That isn’t a device code. It has 16 letters and digits.")
  key, rest = key_from("sync", saved[1]) if saved else "", (saved or code)[2].strip()
  require(key or not saved, "That sync key has a mistake in it.")
  relay = " ".join(relay_urls(rest)) if rest else sync_settings()["relay"]
  former = keyring_value("key") if sync_settings()["method"] == "code" and not other_devices(read_memory()) else ""
  with SYNCING, open_line(relay) as line:
    if not key:
      owner = code_owner(re.sub(r"[\s-]", "", code[1]).upper().replace("O", "0").replace("I", "1").replace("L", "1"))
      event, held = read_code(line, owner), {}
      with suppress(Exception): held = owner.open(event)
      key = held.get("key")
      require(isinstance(key, str) and re.fullmatch("[0-9a-f]{64}", key), "That code was used or is too old. Make a new one.")
      require(event["created_at"] >= time.time() - (CODE_MINUTES + 1) * 60, "That code is too old, or this device’s clock is wrong.")
      put_code(line, owner, {}, event)
      end = time.monotonic() + 60
      while held.get("wait") and time.monotonic() < end:
        time.sleep(.5)
        with suppress(Exception):
          if owner.open(read_code(line, owner)).get("ready"): break
    use_key(key)
    save_sync(method="code", relay=relay)
    told = sync_text(sync_once(line, True))
    if former and former != key:
      with suppress(ValueError, OSError): erase_key(line, former)  # Nobody else had that one.
    return told
def sync_text(result): return ("Synced. Sent and received changes." if result[1] else "Synced. Received changes.") if result[0] else "Synced. Sent your changes." if result[1] else "Synced. Nothing new."
def sync_now():
  with open_line() as line: return sync_text(sync_once(line, True))

def sign_in(secret, fresh=""):
  """Your account holds the sync key, encrypted. Its own key is only needed here, and isn't kept."""
  require(secret, "Enter your account key first.")
  key = key_from("nsec", secret) or (secret.strip().lower() if re.fullmatch("[0-9a-fA-F]{64}", secret.strip()) else "")
  require(key, "That isn’t a Nostr account key. It starts with nsec1.")
  account = Owner(key)
  with SYNCING, open_line(own=True) as line:
    def read():
      newest, sure = line.get(account, d=[ACCOUNT_LABEL])
      event = newest.get(ACCOUNT_LABEL)
      require(event or sure and line.all(), "Cannot reach every relay.")
      known = account.open(event).get("key") if event else ""
      require(not event or isinstance(known, str) and re.fullmatch("[0-9a-f]{64}", known), "The sync key on the relay can’t be read.")
      return event, known
    event, known = read()
    if not known or fresh:
      known = fresh or keyring_value("key") or new_key()
      try: line.send(account.seal(ACCOUNT_LABEL, compact({"key": known}), next_stamp(*([event["created_at"]] if event else []))))
      except ValueError as error:
        if fresh or not re.search("replaced|newer", str(error)): raise
      if not fresh:  # Two devices can sign in at the same moment. Both then use the key that stayed.
        time.sleep(1.5)
        known = read()[1] or known
    use_key(known)
    keyring_value("nostr", remove=True)
    return sync_text(sync_once(line, True))
def erase_key(line, key, tell=False):
  """Delete what the relays hold under a sync key. Devices that still have it are told that it moved."""
  old = Owner(key)
  moved = old.label("moved")
  if tell: line.send(old.seal(moved, compact({"moved": True}), next_stamp(), ["t", old.label("rows")]))  # Told first, so they don't put back what goes.
  events = [event for label, event in line.get(old)[0].items() if label != moved]
  created = next_stamp(*(event["created_at"] for event in events))
  # Not every relay deletes when asked, but each keeps only the newest event at a label, so an empty one takes its place first. What backup relays hold ends by itself.
  empty = [] if line.spare else [old.sign(30078, "", [["d", next(tag[1] for tag in event["tags"] if tag[0] == "d")]], created) for event in events]
  for start in range(0, len(empty), 20):
    for event, taken in zip(empty[start:start + 20], line.send_all(empty[start:start + 20])):
      if taken is not True: line.send(event)
  events += empty
  for start in range(0, len(events), 200): line.send(old.sign(5, "", [["k", "30078"], *(["e", event["id"]] for event in events[start:start + 200])], created))
def change_key(secret=""):
  """For a lost device: everything goes under a new key, and what was under the old one is deleted."""
  old, key = keyring_value("key"), new_key()
  with SYNCING, open_line(own=True) as line:
    sync_once(line, True)
    if sync_settings()["method"] == "code": use_key(key)
    else: sign_in(secret, key)
    sync_once(line, True)
    erase_key(line, old, True)
  return "New sync key made. Add your other devices again."

def qr_text(text):
  """A QR code of up to 220 bytes in half blocks: versions 2 to 9, lowest error correction, first mask."""
  data, checks, splits = text.encode(), (10, 15, 20, 26, 18, 20, 24, 30), (1, 1, 1, 1, 2, 2, 2, 2)
  marks, room = lambda v: v // 7 + 2, lambda v: ((16 * v + 128) * v + (119 if v < 7 else 83) - (25 * marks(v) - 10) * marks(v)) // 8
  at = next((i for i in range(8) if len(data) + 2 <= room(i + 2) - checks[i] * splits[i]), None)
  if at is None: return ''
  version, size, check, blocks = at + 2, 4 * at + 25, checks[at], splits[at]
  raw, total = [4, len(data), *data, 0], room(version) - check * blocks
  words = [(a << 4 | b >> 4) & 255 for a, b in zip(raw, raw[1:])]
  words += [(236, 17)[i % 2] for i in range(total - len(words))]
  def times(a, b):
    result = 0
    while b:
      if b & 1: result ^= a
      a, b = a << 1 ^ (a >> 7) * 285, b >> 1
    return result
  divisor, root = [1], 1
  for _ in range(check): divisor, root = [n ^ (times(divisor[i - 1], root) if i else 0) for i, n in enumerate(divisor + [0])], times(root, 2)
  rows, extra, start = [], [], 0
  for i in range(blocks):
    part = words[start:(start := start + (total + i) // blocks)]
    rest = part + [0] * check
    for j in range(len(part)):
      lead = rest[j]
      for k, n in enumerate(divisor): rest[j + k] ^= times(n, lead)
    rows.append(part)
    extra.append(rest[len(part):])
  weave = lambda lists: [part[i] for i in range(len(lists[-1])) for part in lists if i < len(part)]
  stream, grid, end = weave(rows) + weave(extra), [[None] * size for _ in range(size)], size - 7
  def square(row, column, reach):
    for r in range(max(0, row - reach), min(size, row + reach + 1)):
      for c in range(max(0, column - reach), min(size, column + reach + 1)): grid[r][c] = max(abs(r - row), abs(c - column)) not in (reach / 2, 4)
  for i in range(size): grid[6][i] = grid[i][6] = i % 2 == 0
  for row, column in ((3, 3), (3, end + 3), (end + 3, 3)): square(row, column, 4)
  step = -(-(4 * version + 4) // (2 * marks(version) - 2)) * 2
  spots = [end - (marks(version) - 1 - i) * step if i else 6 for i in range(marks(version))]
  for r in spots:
    for c in spots:
      if (r > 6 or 6 < c < end) and (c > 6 or r < end): square(r, c, 2)
  for i in range(15): grid[i if i < 6 else i + 1 if i < 8 else size - 15 + i][8] = grid[8][size - 1 - i if i < 8 else 7 if i < 9 else 14 - i] = bool(0x77c4 >> i & 1)  # The level and the mask.
  grid[size - 8][8] = True
  if version > 6:
    code = version
    for _ in range(12): code = code << 1 ^ (code >> 11) * 0x1f25
    for i in range(18): grid[size - 11 + i % 3][i // 3] = grid[i // 3][size - 11 + i % 3] = bool((version << 12 | code) >> i & 1)
  bit = 0
  for right in [*range(size - 1, 6, -2), *range(5, 0, -2)]:
    for i in range(size):
      r = i if right + 1 & 2 else size - 1 - i
      for c in (right, right - 1):
        if grid[r][c] is None: grid[r][c], bit = bool((stream[bit >> 3] if bit >> 3 < len(stream) else 0) >> 7 - bit % 8 & 1) != ((r + c) % 2 == 0), bit + 1
  blank = [False] * (size + 4)
  grid = [blank, blank, *([False, False, *row, False, False] for row in grid), blank, blank, blank]
  return '\n'.join(''.join(' ▀▄█'[a + 2 * b] for a, b in zip(*grid[i:i + 2])) for i in range(0, size + 4, 2))

class Syncer(threading.Thread):
  """Syncs by itself in the background: soon after each change here, and as soon as another device sends something."""
  def __init__(self):
    super().__init__(daemon=True)
    self.stopped, self.error, self.at, self.busy, self.line, self.step = threading.Event(), "", 0, False, None, ("", 0, 0)
    self.wanted, self.parts, self.refused, self.unheard = None, {}, {}, 0  # The PDF it asks for, what came so far, and what this computer can’t keep.
  def on(self): return (settings := sync_settings())["method"] == "link" and bool(settings["file"]) or settings["method"] in ("code", "nostr") and bool(keyring_value("key"))
  def state(self):
    files, settings = {}, sync_settings()
    for path in [*deck_files(), *([Path(settings["file"])] if settings["method"] == "link" and settings["file"] else [])]:
      with suppress(OSError): files[path] = version_of(path)
    return files, known_decks(), settings, keyring_value("key")
  def text(self):
    if self.busy:
      text, done, total = self.step
      return f"{text}…  {bar(done, total)}  {done} of {total}" if total > 8 else "Syncing…"
    if self.error: return f"Not synced: {self.error.rstrip('.')}. It keeps trying." if self.on() else f"Not synced: {self.error}"
    return f"Synced {when_ago(self.at)}. {'The relay doesn’t answer, so backup relays stand in.' if self.line and self.line.spare else 'Changes sync by themselves.'}" + self.pdf_text() if self.at and self.on() else ""
  def pdf_text(self):
    if not (wanted := self.wanted): return "".join(" " + why for why in self.refused.values())
    return f" Getting {wanted['name']} from another device: {100 * len(wanted['parts']) // piece_count(wanted['size'])}%." if wanted["parts"] else f" {wanted['name']} isn’t on this device yet. Keep the app open on a device that has it."
  def trade(self):
    """Give other devices the PDFs they ask for, and get the missing ones of this device's decks. All of it is encrypted."""
    heard, self.line.pdf, wanted = self.line.pdf, [], self.wanted
    if not heard and not (wanted and time.monotonic() > wanted["until"]): return
    owner, me, said = Owner(keyring_value("key")), read_memory()["device"], []
    say = lambda message: said.append(owner.seal(owner.label("pdf"), compact({"pdf": {"from": me, **message}}), int(time.time()), kind=PDF_KIND))
    ask = False
    for event in heard:
      with suppress(Exception):
        message = owner.open(event)["pdf"]
        if message["from"] == me or message.get("to") not in (None, "", me): continue
        if message.get("need"):
          path = next(path for source in all_sources() if source["id"] == message["need"] and (path := source_path(source)).is_file())
          with path.open("rb") as file:
            for number in message["pieces"][:PIECES_AT_ONCE]:
              file.seek(number * PIECE_SIZE)
              if part := file.read(PIECE_SIZE): say({"to": message["from"], "id": message["need"], "n": number, "part": base64.b64encode(part).decode()})
        elif wanted and message.get("id") == wanted["id"] and message["n"] in range(piece_count(wanted["size"])):
          wanted["parts"][message["n"]] = base64.b64decode(message["part"])
          wanted.update({"from": wanted["from"] or message["from"], "until": time.monotonic() + 5})
          self.unheard = 0
          wanted["asked"].discard(message["n"])
          ask = not wanted["asked"]
    if wanted and len(wanted["parts"]) == piece_count(wanted["size"]):
      data = b"".join(wanted["parts"][number] for number in sorted(wanted["parts"]))
      try:
        require(source_id(data) == wanted["id"] and data.startswith(b"%PDF-"), "It is damaged.")
        write_bytes(source_path(wanted), data)
      except (ValueError, OSError) as error: self.refused[wanted["id"]] = f"{wanted['name']} can’t be kept here: {getattr(error, 'strerror', None) or error}"  # Not asked for again until the next start.
      del self.parts[wanted["id"]]
      self.want()
      wanted, ask = self.wanted, True
    if wanted and (ask or time.monotonic() > wanted["until"]):
      if not ask:  # No answer, so ask any device, for the next PDF, ever more slowly.
        self.unheard += 1
        self.want(True)
        wanted = self.wanted
      pieces = [number for number in range(piece_count(wanted["size"])) if number not in wanted["parts"]][:PIECES_AT_ONCE]
      wanted.update(asked=set(pieces), until=time.monotonic() + min(60, 5 * 2 ** min(self.unheard, 4)))
      say({"to": wanted["from"], "need": wanted["id"], "pieces": pieces})
    if said: self.line.send_all(said)
  def want(self, after=False):
    """Choose the missing PDF to ask for: still the same one, or the one after it."""
    missing = {source["id"]: source for source in all_sources() if source["id"] not in self.refused and not source_path(source).is_file()}
    now, ids = (self.wanted or {}).get("id"), list(missing)
    if now in missing and not after: return
    identity = ids[(ids.index(now) + 1 if now in missing else 0) % len(ids)] if ids else None
    self.wanted = identity and {**missing[identity], "parts": self.parts.setdefault(identity, {}), "asked": set(), "from": "", "until": 0}
  def run(self):
    done, tries, fresh = None, 0, True
    while not self.stopped.is_set():
      try:
        if sync_settings()["method"] == "nostr" and not keyring_value("key") and keyring_value("nostr"): sign_in(keyring_value("nostr"))  # Kept by an older version.
        if not self.on():
          self.hang_up()
          done, fresh = None, True
          self.stopped.wait(1)
          continue
        state = self.state()
        link = state[2]["method"] == "link"
        if not link and (not self.line or not self.line.fit() or done and done[2:] != state[2:]):
          self.hang_up()
          self.line, fresh = reach(state[2]["relay"], failed=tries == 1 and has_backups(state[2]["relay"])), True
        heard = not link and self.line.heard
        fresh |= not link and clock() - self.at > 5 * MINUTE  # A connection that was quiet for so long may have missed something.
        if (heard or fresh or state != done) and HANDS.acquire(blocking=False):
          try: self.sync(link, fresh)
          finally: HANDS.release()
          done, tries, fresh = state, 0, False  # What changed meanwhile, also by this sync, is looked at once more.
        elif link: self.stopped.wait(1)
        else:
          self.line.wait(.05)
          self.trade()
      except Exception as error:
        self.error, self.busy = str(error) or type(error).__name__, False
        self.hang_up()
        done, fresh = None, True
        self.stopped.wait(.3 if not tries and has_backups(sync_settings()["relay"]) else min(60, 10 * 2 ** min(tries, 3)) * (.7 + random.random() * .3))
        tries += 1
    self.hang_up()
  def sync(self, link, fresh):
    self.busy = True
    try:
      if link: received = fold_file(Path(sync_settings()["file"]))
      else:
        received = sync_once(self.line, fresh=fresh)[0]
        if fresh:
          memory = read_memory()
          self.line.listen(Owner(keyring_value("key")), max(0, memory["newest"] - 60), {row[0] for row in memory["seen"].values()})
        self.want()
      self.error, self.at = "", clock()
      if received: refresh_home()
    finally: self.busy = False
  def hang_up(self):
    if self.line: self.line.close()
    self.line = None
  def finish(self):
    """Send the last answers before the app closes."""
    self.stopped.set()
    self.join(3)
    with suppress(Exception):
      if self.on() and HANDS.acquire(timeout=1):
        if sync_settings()["method"] == "link": fold_file(Path(sync_settings()["file"]))
        else:
          with open_line() as line: sync_once(line)
SYNCER = Syncer()
def when_ago(at): return "just now" if (minutes := round((clock() - at) / MINUTE)) < 1 else f"{plural(minutes, 'minute')} ago" if minutes < 60 else "on " + local(at)

STYLE = Style.from_dict({'frame.border': '#767676', 'frame.label': 'bold', 'btn': 'bg:#39424f #ffffff', 'primary': 'bg:#0a4fc4 #ffffff bold', 'focus': 'bg:#ffcd00 #000000 bold', 'included': 'bg:#0b6b31 #ffffff', 'excluded': 'bg:#ab1d15 #ffffff', 'radio-selected': 'bg:#ffcd00 #000000 bold', 'muted': '#767676', 'field': 'bg:#dfe6f2 #000000', 'qr': 'bg:#ffffff #000000'})

# Study rules, the same as the web app's. Dates are in milliseconds. A setting is [label, name, lowest, highest] or [label, name, kind].
STUDY = {'feedback': True, 'exam': '', 'newPerDay': 10, 'maxReviews': 30, 'wrong': {'gap': 5, 'after': '1d'}, 'guess': {'gap': 0, 'after': '1d'}, 'right': ['1d', '3d', '7d', '14d'], 'rightGap': 0,
  'mock': {'tailor': False, 'count': 50, 'pass': 80, 'minutes': 0, 'back': True, 'skips': 0, 'skipWrong': False, 'result': False, 'key': False, 'endRight': 0, 'endWrong': 0, 'shuffleQuestions': True, 'shuffleAnswers': False}, 'readyDays': 3, 'boss': {'size': 15, 'minis': 5, 'misses': 1, 'hits': 2, 'window': '1d'}, 'streak': {'answers': 10, 'misses': 1, 'per': 'week'}}
RULES = [('Show answers right away', 'feedback', 'flag'), ('exam date (YYYY-MM-DD, or blank)', 'exam', 'date'), ('new questions a day', 'newPerDay', 0, 500), ('most reviews a session', 'maxReviews', 1, 500),
  ('wrong: again after this many questions (0 = not today)', 'wrong.gap', 0, 100), ('wrong: then after', 'wrong.after', 'wait'),
  ('lucky guess: again after this many questions', 'guess.gap', 0, 100), ('lucky guess: then after', 'guess.after', 'wait'), ('right: again after this many questions (0 = not today)', 'rightGap', 0, 100), ('right: then after, in a row', 'right', 'waits'),
  ('ready after right answers on this many days', 'readyDays', 1, 30), ('boss round: questions', 'boss.size', 1, 100), ('boss round: kept for mini bosses, which you skipped (0 = none)', 'boss.minis', 0, 100), ('boss: wrong answers to enter', 'boss.misses', 1, 20),
  ('boss: right answers to beat', 'boss.hits', 1, 10), ('boss: count one right answer per', 'boss.window', 'wait'),
  ('streak: answers that make a day count', 'streak.answers', 1, 500), ('streak: days off', 'streak.misses', 0, 20), ('streak: days off every (week or month)', 'streak.per', 'period')]
EXAM_RULES = [('questions', 'mock.count', 1, 500), ('pass mark (%)', 'mock.pass', 1, 100), ('minutes (0 = no limit)', 'mock.minutes', 0, 600), ('skips (blank = no limit)', 'mock.skips', 'skips'),
  ('end at this many right (0 = never)', 'mock.endRight', 0, 500), ('end at this many wrong (0 = never)', 'mock.endWrong', 0, 500),
  ('Tailor exam', 'mock.tailor', 'flag'), ('Random question order', 'mock.shuffleQuestions', 'flag'), ('Random answer order', 'mock.shuffleAnswers', 'flag'), ('Can go back', 'mock.back', 'flag'), ('Skips count as wrong', 'mock.skipWrong', 'flag'),
  ('Say if each answer is right', 'mock.result', 'flag'), ('Show the right answer after a miss', 'mock.key', 'flag')]
MINUTE, DAY = 60_000, 86_400_000

@lru_cache(maxsize=1000)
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
  if rule[2] == 'flag': return type(value) is bool
  if rule[2] == 'skips': return value is None or type(value) is int and 0 <= value <= 500
  if rule[2] == 'date':
    with suppress(ValueError, TypeError, OverflowError): return value == '' or bool(re.fullmatch(r'\d{4}-\d\d-\d\d', value) and exam_time(value))
    return False
  if rule[2] == 'waits': return isinstance(value, list) and bool(value) and all(isinstance(wait, str) and parse_wait(wait) for wait in value)
  return value in ('week', 'month') if rule[2] == 'period' else isinstance(value, str) and bool(parse_wait(value))

MISSING = object()  # Not the same as None, which means no limit.
def setting(source, path, value=MISSING):
  *parents, last = path.split('.')
  for key in parents: source = source.get(key) if isinstance(source, dict) else None
  if value is not MISSING: source[last] = value
  return source.get(last, MISSING) if isinstance(source, dict) else MISSING

def read_study(data):
  """The defaults, with the deck's own exam rules over them, and your settings over those."""
  result = deepcopy(STUDY)
  for source in ({'mock': data.get('metadata', {}).get('mock')}, data.get('study')):
    for rule in RULES + EXAM_RULES:
      if fits(rule, value := setting(source, rule[1])): setting(result, rule[1], deepcopy(value))
  return result

def save_study(data, study):
  data['study'] = {**study, 'updated': clock()}
  data.change(progress=True)

@lru_cache(maxsize=None)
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

def today_plan(data, study, questions=None):
  """Return (due questions, new questions, how many new ones to use, more).
  Once today is done, `more` holds a few extra new ones, or else the ones you haven't seen for longest."""
  current, tracking = clock(), data['tracking']
  plans = {key: plan for key, row in tracking.items() if (plan := schedule(study, key, row))}
  started = sum(first >= add_days(current, 0) for first, _ in plans.values())
  if questions is None: questions = study_pool(data)
  due = sorted((q for q in questions if q['id'] in plans and plans[q['id']][1] <= current), key=lambda q: plans[q['id']][1])
  fresh = [q for q in questions if q['id'] not in plans]
  count = min(len(fresh), max(0, study['newPerDay'] - started))
  resting = sorted((q for q in questions if q['id'] in plans and plans[q['id']][1] > current), key=lambda q: attempts(tracking[q['id']])[-1][0])
  extra = study['newPerDay'] or STUDY['newPerDay']
  more = [] if due or count else random.sample(fresh, min(len(fresh), extra)) or resting[:extra]
  return due, fresh, count, more

def right_days(row):
  days = set()
  for at, result, _ in attempts(row): days = days | {add_days(at, 0)} if result == 'right' else set()
  return len(days)

def readiness(study, row):
  """How ready one question is, from 0 to 1. Each day it was answered right counts, up to the days a ready question needs."""
  return min(right_days(row), study['readyDays']) / study['readyDays']

def boss_state(study, row):
  """Return (misses, hits, time of the next possible hit)."""
  misses, hits, ready = 0, 0, float('-inf')
  for at, result, _ in attempts(row):
    misses += result == 'wrong'
    if result != 'right': hits, ready = 0, float('-inf')
    elif at >= ready: hits, ready = hits + 1, after(at, study['boss']['window'])
  return misses, hits, ready

def boss_plan(data, study, questions=None):
  """Return (bosses that can be hit now, mini bosses, extra). A mini boss is a question you skipped.
  With no boss ready, `extra` holds the resting ones to keep going with, or the defeated ones when none is left."""
  if questions is None: questions = study_pool(data)
  minis = [q for q in questions if study['boss']['minis'] and is_skipped(q, data['tracking'].get(q['id'], {}))]
  states = [(q, *boss_state(study, data['tracking'].get(q['id']))) for q in questions if data['tracking'].get(q['id'], {}).get('wrong')]
  bosses = [state for state in states if state[1] >= study['boss']['misses']]
  alive = [state for state in bosses if state[2] < study['boss']['hits']]
  ready = sorted((state for state in alive if state[3] <= clock()), key=lambda state: (-state[1], state[2]))
  extra = [] if ready or minis else [state[0] for state in alive or bosses]
  return [state[0] for state in ready], minis, extra

def boss_round(data, study):
  """Some places are kept for mini bosses. They also take the places that full bosses leave open."""
  (ready, minis, extra), size = boss_plan(data, study), study['boss']['size']
  small = random.sample(minis, min(len(minis), size, max(study['boss']['minis'], size - len(ready))))
  picked = ready[:size - len(small)] + small + random.sample(extra, min(len(extra), size))
  return random.sample(picked, len(picked))

def boss_text(study, row):
  """What is left to beat a boss. One right answer beats a mini boss."""
  misses, hits, _ = boss_state(study, row)
  boss = misses >= study['boss']['misses']
  if not attempts(row): return 'Mini boss: 1 right answer to beat it.'
  return 'Beaten!' if hits >= (study['boss']['hits'] if boss else 1) else f"{plural(study['boss']['hits'] - hits, 'more right answer')} to beat it." if boss else ''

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

def plural(count, word): return f"{count} {word}{'' if count == 1 else 's'}"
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

@lru_cache(maxsize=None)
def pages_folder():
  """One private folder for the pages we open. It is deleted when the app closes."""
  import tempfile
  return tempfile.TemporaryDirectory(prefix='practice-', ignore_cleanup_errors=True) if sys.version_info >= (3, 10) else tempfile.TemporaryDirectory(prefix='practice-')
def open_page(title, content):
  """Show some HTML in the browser."""
  path = Path(pages_folder().name) / f'{uuid4().hex}.html'
  path.write_text(f'<!doctype html><meta charset="utf-8"><title>{title}</title>{content}', encoding='utf-8')
  webbrowser.open(path.as_uri())

def open_pictures(images):
  drawn = ''.join(f'<img src="{html.escape(image["src"], quote=True)}" style="max-width:96vw;max-height:96vh">' for image in images)
  open_page('Picture', '<body style="margin:0;display:grid;gap:16px;place-items:center;min-height:100vh;background:#fff">' + drawn)

def open_link(url):
  # Windows drops "#page=" from a file link it is given directly, so a small page passes it on.
  if url.startswith('file:'): open_page('Manual', f'<meta http-equiv="refresh" content="0;url={html.escape(url, quote=True)}">')
  else: webbrowser.open(url)

def typed_path(text): return Path(str(text).strip().strip('\'"')).expanduser()

def picture_room(count): return 45000 if count < 2 else 56000 // count  # One synced question has to hold all its pictures.

def load_picture(path, limit=45000):
  """Read a picture file as text small enough to travel inside one synced question."""
  path = typed_path(path)
  kind = PICTURES.get(path.suffix.lower())
  require(kind, 'Use an SVG, PNG, JPEG, WebP or GIF picture.')
  require(path.is_file(), f'There is no file {path.name} there.')
  content = path.read_bytes()
  encode = lambda kind, content: f'data:image/{kind};base64,' + base64.b64encode(content).decode()
  if len(src := encode(kind, content)) <= limit: return src
  require(kind != 'svg+xml', 'This SVG file is too large to store.')
  try: from PIL import Image, ImageOps
  except ImportError: raise ValueError('Large pictures need Pillow: python -m pip install pillow') from None
  try: image = ImageOps.exif_transpose(Image.open(io.BytesIO(content))).convert('RGBA')
  except OSError: raise ValueError(f'Could not read {path.name}.') from None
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
      changes['question', q['id']] = {**q, 'image': {**(q.get('image') or {}), 'src': load_picture(path, picture_room(1 + len(q.get('images') or [])))}}
  require(changes, 'No picture name matches a question ID.')
  data.change(changes)
  return f"Added {plural(len(changes), 'picture')}."

def submit(value=None, event=None):
  if isinstance(value, InputKeys): get_app().key_processor.feed(KeyPress(value))
  elif value is KeyboardInterrupt: get_app().exit(exception=KeyboardInterrupt())
  else: get_app().exit(result=value() if callable(value) else value)

def fold(text, indent=0, margin=4): return fold_to(text, max(20, shutil.get_terminal_size().columns - margin - indent), indent)
@lru_cache(maxsize=500)
def fold_to(text, room, indent):
  """Break long lines between words. prompt_toolkit breaks them anywhere."""
  lines = [part for line in text.split('\n') for part in ([line] if get_cwidth(line) <= room else textwrap.wrap(line, room, break_on_hyphens=False) or [''])]
  return ('\n' + ' ' * indent).join(lines)
class Label(Text):
  def __init__(self, text, **options): super().__init__(text if isinstance(text, list) else lambda: fold(text() if callable(text) else text), **options)

class LiveButton(Button):
  """A button whose text can be a function."""
  text = property(lambda self: self.words() if callable(self.words) else self.words, lambda self, words: setattr(self, 'words', words))
def button(text, value, style='', enabled=True):
  widget = LiveButton(text, handler=partial(submit, value) if enabled else None, width=max(5, len(text() if callable(text) else text) + 2))
  widget.window.style = lambda: 'class:muted' if not enabled else 'class:focus' if get_app().layout.has_focus(widget) else style or 'class:btn'
  widget.control.focusable = Condition(lambda: enabled)
  return widget

def row(*items):
  items = [button(*item) if isinstance(item, tuple) else item for item in items]
  widths = [to_container(item).preferred_width(1000).preferred or 0 for item in items]
  def wrapped():
    room, used, lines = get_app().output.get_size().columns - 4, 0, [[]]
    for item, width in zip(items, widths):
      if used and used + width > room: used, lines = 0, lines + [[]]
      lines[-1].append(item)
      used += width + 1
    return HSplit([VSplit(line, padding=1) for line in lines])
  return DynamicContainer(wrapped)

HOME = None  # The home screen while it shows, so that a sync can refresh it.
def refresh_home():
  if app := HOME: app.loop.call_soon_threadsafe(lambda: app.is_running and not app.future.done() and app.exit(result='refresh'))
def view(title, body, actions=(), keys=None, focus=None, header=(), work=None, deadline=None, waiting=None, home=False):
  # `work` runs while you wait. `waiting` runs too, but closing the screen stops it.
  global HOME
  stopped = threading.Event()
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
    try: submit(await asyncio.to_thread(work or partial(waiting, stopped)))
    except Exception as error: submit('Not synced: ' + str(error))
  async def expire():
    await asyncio.sleep(max(0, deadline - time.monotonic()))
    submit('time')
  if home: HOME = app
  try: return app.run(pre_run=lambda: app.create_background_task(run_work() if work or waiting else expire()) if work or waiting or deadline else None)
  finally:
    HOME = None
    stopped.set()

def confirm(text, yes): return view('Are you sure?', [Label(text)], [(yes, True), ('Cancel', None)])
def notice_line(text): return Label(text, style='class:excluded' if text else '')
def keeps_edits(before, after): return before == after or confirm('Leave without saving?', 'Leave')
def choices(labels, selected=0):
  labels = [fold(label, 8) for label in labels]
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

def text_field(text='', height=1, **options): return TextArea('' if text is None else str(text), height=height, multiline=height != 1, style='class:field', **options)
def text_area(text):
  text = fold(str(text), margin=5)
  return TextArea(text=text, read_only=True, scrollbar=True, wrap_lines=True, height=min(max(5, shutil.get_terminal_size().lines - 5), text.count('\n') + 3))

def message(text, title=''):
  area = text_area(text)
  return view(title, [area], [('Close', None)], keys={'enter': None, 'left': None}, focus=area)

def choice_texts(q):
  """Choices as text. An answer that is a picture shows its description."""
  images = q.get('choiceImages') or []
  return [(images[i].get('alt') or f'Picture {i + 1}') if i < len(images) and images[i] else plain(text) for i, text in enumerate(q['choices'])]

def details(q, choice=-1, show_key=True):
  answer = q['answer']
  chosen = '' if choice == -1 else 'Skipped\n' if choice == SKIPPED else ('✓ ' if show_key and answer is not None and choice == answer else '✗ ' if show_key and answer is not None else '') + 'Choice: ' + choice_texts(q)[choice] + '\n'
  return chosen + ('' if not show_key else 'Answer: Not verified.' if answer is None else '✓ Answer: ' + choice_texts(q)[answer])

SKIPPED = -2  # A question skipped in an exam where that counts as wrong.
def review(misses, skipped=()):
  wrong, passed_over = [(q, chosen) for q, chosen in misses if chosen != SKIPPED], [*((q, SKIPPED) for q in skipped)]
  return '\n'.join(f'{name}: {len(rows)}\n' + '\n'.join(plain(q['question']) + '\n' + details(q, chosen) + '\n' for q, chosen in rows)
    for name, rows in (('Wrong', wrong), ('Skipped', passed_over)) if rows) or 'No wrong answers in this session.'

def session(questions, answers):
  return [(q, chosen) for q, chosen in zip(questions, answers) if q['answer'] is not None and chosen != q['answer']]

def one_per_group(questions):
  """A mock exam never asks the same point twice: one question, picked at random, stands for each overlapping group and each wording."""
  wording = lambda q: (' '.join(re.findall(r'[^\W_]+', q['question'].lower())), tuple(image['src'] for image in pictures_of(q, 'question')))
  picked = {q.get('overlap') or q['id']: q for q in random.sample(questions, len(questions))}
  picked = {id(q) for q in {wording(q): q for q in picked.values()}.values()}
  return [q for q in questions if id(q) in picked]

def tailored_exam(data, study, questions, size):
  """Return the places of the questions for a tailored exam: about half misses and lucky guesses that are not solid yet, a third
  new questions and the rest ones you know. Weak topics, recent trouble and questions not seen for long get better odds.
  Overlapping questions share their history."""
  key, topic = lambda q: q.get('overlap') or q['id'], lambda q: (q.get('topic') or '').lower()
  events, topics = defaultdict(list), defaultdict(lambda: [1, 5])
  for q in data.questions:
    for at, result, _ in attempts(data['tracking'].get(q['id'])):
      events[key(q)].append((at, result))
      topics[topic(q)][0] += result != 'right'
      topics[topic(q)][1] += 1
  lists = [], [], []
  for i, q in enumerate(questions):
    past, days, since = sorted(events[key(q)]), set(), 0
    for at, result in past: days, since = (days | {add_days(at, 0)}, since + 1) if result == 'right' else (set(), 0)
    misses, topic_odds = sum(result != 'right' for _, result in past), topics[topic(q)][0] / topics[topic(q)][1]
    if not past: kind, odds = 1, topic_odds
    elif misses and len(days) < study['readyDays']: kind, odds = 0, misses / (1 + since) ** 2
    else: kind, odds = 2, topic_odds * (1 + (clock() - past[-1][0]) / 3_600_000)
    lists[kind].append((random.expovariate(max(odds, 1e-9)), i))
  half, third = -(-size // 2), int(size * .3 + .5)
  shares, ranked = (half, third, size - half - third), [[i for _, i in sorted(rows)] for rows in lists]
  picked = [i for rows, share in zip(ranked, shares) for i in rows[:share]]
  picked += [i for rows, share in zip(ranked, shares) for i in rows[share:]][:size - len(picked)]
  return random.sample(picked, len(picked))

def pick(data, mode, study):
  if mode == 'today':
    due, fresh, count, more = today_plan(data, study)
    return mix_topics(due[:study['maxReviews']]) + mix_topics(random.sample(fresh, count)) + mix_topics(more)
  questions = {'boss': lambda: boss_round(data, study), 'exam': lambda: study_pool(data)}.get(mode, lambda: pool(data.questions, *load_filters(data), data['tracking'], study['readyDays']))()
  if mode != 'exam': return random.sample(questions, len(questions))
  questions = one_per_group(questions)
  size = min(len(questions), study['mock']['count'])
  picked = tailored_exam(data, study, questions, size) if study['mock']['tailor'] else random.sample(range(len(questions)), size)
  return [questions[i] for i in (picked if study['mock']['shuffleQuestions'] else sorted(picked))]

# "All of the above" stays last. Answers such as "Both A and B" name others by place, so those questions keep their order.
NAMES_PLACES = re.compile(r'(both |neither |either )?[a-f](( ?, ?(and |or )?| (and|or|nor|&) )[a-f])+\W*$|.*\b(both|neither|either) of the above\b', re.I | re.S)
STAYS_LAST = re.compile(r'\b(all|none|any|each)( of)? the above\b', re.I)
def answer_order(q, shuffled):
  places = list(range(len(q['choices'])))
  if not shuffled or any(NAMES_PLACES.match(text.strip()) for text in q['choices']): return places
  last = [i for i in places if STAYS_LAST.search(q['choices'][i])]
  return random.sample(rest := [i for i in places if i not in last], len(rest)) + last

def right_count(questions, answers): return sum(chosen == q['answer'] for q, chosen in zip(questions, answers))
def exam_over(s):
  """Whether enough answers are right or wrong to end the mock exam."""
  if not s.mock: return False
  right = right_count(s.questions, s.answers)
  return bool(s.mock['endRight'] and right >= s.mock['endRight'] or s.mock['endWrong'] and len(s.answers) - right >= s.mock['endWrong'])

def requeue(s, q, result):
  # A right answer comes back once per session. Misses and lucky guesses come back every time.
  rights = sum(other is q and s.answers[i] == q['answer'] and not s.event(i).get('guess') for i, other in enumerate(s.questions[:len(s.answers)]))
  gap = s.study[result]['gap'] if result != 'right' else s.study['rightGap'] if rights == 1 else 0
  if q in s.questions[s.index + 1:]: del s.questions[s.questions.index(q, s.index + 1)]
  if s.mode == 'today' and gap: s.questions.insert(min(s.index + 1 + gap, len(s.questions)), q)

def save_progress(data):
  """Return what went wrong, if anything. The quiz goes on, and the next save has everything."""
  try: return data.change(progress=True) or ''
  except (OSError, ValueError) as error: return f'Not saved yet: {error}'

def record(s, q, choice):
  """Save an answer and decide when the question comes back."""
  s.answers.append(choice)
  s.times.append(now())
  guess, s.guessing = s.guessing or s.index in s.revealed, False
  if q['answer'] is not None:
    wrong = choice != q['answer']
    s.row(q).setdefault('wrong' if wrong else 'correct', []).append({'at': s.times[-1], **({'answer': q['choices'][choice]} if wrong else {'guess': True} if guess else {})})
    requeue(s, q, 'wrong' if wrong else 'guess' if guess else 'right')
  s.notice = save_progress(s.data)

def valid_link(url): return isinstance(url, str) and bool(re.match(r'https://|file:///[A-Za-z]:/[^\\]+\.pdf(#|$)', url, re.I))

def local_manual(url):
  """Whether the manual's local copy is a PDF on a drive of this computer, and is there."""
  return isinstance(url, str) and bool(re.fullmatch(r'file:///[A-Za-z]:/[^\\"]+\.pdf', url, re.I)) and Path(unquote_to_bytes(url[8:]).decode(errors='replace')).is_file()

MAX_SOURCE = 100_000_000
def valid_source(source): return isinstance(source, dict) and bool(re.fullmatch("[0-9a-f]{32}", str(source.get("id")))) and isinstance(source.get("name"), str) and type(source.get("size")) is int and 0 < source["size"] <= MAX_SOURCE
def sources_of(metadata):
  """The PDFs that a deck brings along, by link. They are files beside the deck, and inside a saved copy."""
  files = (metadata.get("manual") or {}).get("files")
  return {link: source for link, source in files.items() if valid_source(source)} if isinstance(files, dict) else {}
def all_sources(): return [source for path in deck_files() for source in FILES[path][2]]
def piece_count(size): return -(-size // PIECE_SIZE)
def source_path(source): return files_folder() / source_name(source)
def source_id(data): return hashlib.sha256(data).hexdigest()[:32]
def keep_sources(raw):
  """Take the PDFs out of a loaded deck and put them beside it."""
  files = raw.pop("files", None)
  for source in sources_of(raw.get("metadata") or {}).values():
    if isinstance(files, dict) and isinstance(files.get(source["id"]), str) and not source_path(source).is_file():
      data = base64.b64decode(files[source["id"]])
      with suppress(zlib.error):
        if data[:1] == b"\x1f": data = zlib.decompressobj(31).decompress(data, MAX_SOURCE)
      require(source_id(data) == source["id"] and data.startswith(b"%PDF-"), f"{source['name']} in this file is damaged.")
      write_bytes(source_path(source), data)
def source_texts(metadata): return {source["id"]: base64.b64encode(gzip.compress(path.read_bytes(), mtime=0)).decode() for source in sources_of(metadata).values() if (path := source_path(source)).is_file()}
def open_copy(manual, link):
  """The deck's own copy of a link, if it is here."""
  source = sources_of({"manual": manual}).get(link)
  return source_path(source).as_uri() if source and source_path(source).is_file() else link

def manual_link(manual): return manual and (manual['local'] if local_manual(manual.get('local')) else manual.get('url'))
def places_of(q):
  """Where an answer is backed up. Highlights come with the question. Some sign questions list every page with signs, so then only the page that has this sign counts."""
  checks = q.get('validation', {})
  if 'pointers' in checks: return checks['pointers']
  quoted, pages, marks = checks.get('quote'), checks.get('pages', []), {int(page): rows for page, rows in (checks.get('marks') or {}).items()}
  shown = list(marks) if marks and (len(pages) > 4 or any(page != (quoted or {}).get('page') and page not in pages for page in marks)) else pages
  places = []
  for page in dict.fromkeys([*([quoted['page']] if quoted else []), *shown]):
    texts = marks.get(page) or ([[[part], part] for part in (' '.join(part.split()) for part in quoted['text'].split('…')) if part] if quoted and quoted['page'] == page else [])
    places += [{'page': page, 'text': text, 'ends': ends} for ends, text in texts] or [{'page': page}]
  return places
def text_link(place):
  """The part of a link that highlights words in the browser: from the first words to the last."""
  words = (place.get('text') or '').split(' ')
  ends = place.get('ends') or ([' '.join(words[:5]), ' '.join(words[-5:])] if len(words) > 10 else [' '.join(words)])
  return ':~:text=' + ','.join(quote(text, safe="!'()*").replace('-', '%2D') for text in ends) if place.get('text') else ''
def manual_pages(data, q):
  """(page, link) for each place that backs up the answer: a page of the manual, or the address set in the editor."""
  manual, places = data['metadata'].get('manual'), places_of(q)
  pages, links = [place for place in places if 'url' not in place], []
  for place in places:
    link, _, part = place.get('url', '').partition('#')
    copy = open_copy(manual, link)
    if copy != link or local_manual(link) or link.startswith('https://') and not link.startswith(OWN_PDF):
      links.append((re.split(r'[/\\]', readable_link(link))[-1] if no_web(link) else link.split('/')[2], copy + '#' * bool(part or place.get('text')) + part + text_link(place)))
  if not isinstance(manual, dict) or not str(manual.get('url')).startswith('https://'): return links
  offset = manual['page_offset'] if type(manual.get('page_offset')) in (int, float) else 0
  url = open_copy(manual, manual_link(manual))
  return [(f"{place['page']:g}", f"{url}#page={place['page'] + offset:g}" + '&navpanes=0&view=FitH' + text_link(place)) for place in pages] + links

def explanation(data, q):
  """The note, the manual quote and the links that back up an answer, one per line."""
  checks = q.get('validation', {})
  quote = [f"“{checks['quote']['text']}” (manual page {checks['quote']['page']:g})"] if checks.get('quote') else []
  links = [f"{'Manual page ' * page[0].isdigit()}{page}: {url}" for page, url in {page: url.split('&navpanes')[0] for page, url in manual_pages(data, q)}.items()] + [str(ref.get('url')) for ref in checks.get('references', []) if str(ref.get('url')).startswith('https://')]
  return [*([plain(q['note'])] if q.get('note') else []), *quote, *links]

def feedback(s, q, answered, right, guess, pictures):
  """The lines under an answered or revealed question."""
  key, lines = q['answer'], []
  if answered and key is not None: lines.append(Label('✓ Right' if right else '✗ Wrong', style='class:included' if right else 'class:excluded'))
  if key is None: lines.append(Label('No verified answer.'))
  if answered and s.mode == 'boss': lines.append(Label(boss_text(s.study, s.row(q))))
  lines += pictures
  if q.get('note'): lines.append(Label(plain(q['note'])))
  quote = q.get('validation', {}).get('quote')
  if quote: lines.append(Label(f"“{quote['text']}”\n  Manual, page {quote['page']:g}"))
  if pages := manual_pages(s.data, q): lines.append(Label('Manual: page ' + ', '.join(dict.fromkeys(page for page, _ in pages)) + '  (6 or m opens it)', style='class:muted'))
  if answered and key is not None:
    again = s.questions.index(q, s.index + 1) - s.index - 1 if q in s.questions[s.index + 1:] else None
    lines.append(Label((f"Back in {plural(again + 1, 'question')}, then " if again is not None else 'Back ') + when(schedule(s.study, q['id'], s.row(q))[1]) + '.', style='class:muted'))
  return lines

def overlaps(data, q): return [other for other in data.questions if q.get('overlap') and other.get('overlap') == q['overlap'] and other['id'] != q['id']]
def overlaps_text(data, q, show_key):
  """The other questions on the same point, each with the latest result. They share an answer, so answers wait until this one is answered."""
  marks = {'wrong': '✗', 'right': '✓', 'guess': '?'}
  last = lambda other: marks[events[-1][1]] if (events := attempts(data['tracking'].get(other['id']))) else '·'
  rows = [f"{last(other)} {plain(other['question'])}" + (f"\n  {details(other)}" if show_key else '') for other in overlaps(data, q)]
  return '\n\n'.join(([] if show_key else ['Answer first to see their answers.']) + rows)

def ask(s, q, show_key, told):
  """Show one question and return what the user did."""
  index, answered, exam, key, shown_pictures = s.index, s.index < len(s.answers), s.mode == 'exam', q['answer'], pictures_of(q, None if show_key else 'question')
  choice = s.answers[index] if answered else -1
  right, texts, order = answered and choice == key, choice_texts(q), s.orders[q['id']]
  marks = lambda i: ('class:included', '✓') if i == key and (show_key or told and right) else ('class:excluded', '✗') if told and key is not None and i == choice else ('bold', '›') if i == choice else ('', ' ')
  if answered: options = Label([part for at, i in enumerate(order) for part in ((marks(i)[0], f' {marks(i)[1]} {at + 1}. {fold(texts[i], 6)} '), ('', '\n'))][:-1])
  else:
    options = choices([('✓ ' if show_key and i == key else '') + texts[i] for i in order], s.selected)
    options.window.right_margins = []
  can_guess = key is not None and (not answered or right and show_key)
  guess = s.event(index).get('guess') if right else s.guessing
  controls = [('Finish (Enter)' if index + 1 == len(s.questions) or exam_over(s) else 'Next (Enter)', 'next', 'class:primary')] if answered else []
  if can_guess: controls.append((('✓ ' if guess else '') + ('Lucky guess (5)' if answered else "I'm guessing (5)"), 'guess', 'class:included' if guess else ''))
  if s.mock and not answered and s.mock['skips'] != 0:
    left = None if s.mock['skips'] is None else s.mock['skips'] - s.skipped
    controls.append(('Skip' + ('' if left is None else f' ({left} left)') + (' (7)' if len(texts) < 7 else ''), 'skip', '', left != 0 and (s.mock['skipWrong'] or index + 1 < len(s.questions))))
  go_back = not s.mock or s.mock['back']
  tools = [('Back (←)', 'back')] * go_back + ([] if exam else [('Note (8)', 'note'), ('Reveal (9)', 'reveal', '', not show_key), (f'Wrong: {len(session(s.questions, s.answers))} (7)', 'wrong')])
  if shown_pictures: tools.append(('Open picture (p)', 'picture'))
  if show_key and manual_pages(s.data, q): tools.append(('Manual (6)', 'manual'))
  if not exam and overlaps(s.data, q): tools.append(('Overlaps (o)', 'overlaps'))
  tools.append(('End (0)', 'end'))
  remaining = lambda: '%02d:%02d' % divmod(max(0, s.limit - s.elapsed()) if s.limit else s.elapsed(), 60)
  header = [Label(lambda: f'{index + 1} of {len(s.questions)}  {bar(len(s.answers), len(s.questions))}  {remaining()}', style='bold')]
  body = [notice_line(s.notice)]
  if s.mode == 'boss' and not answered: body.append(Label(boss_text(s.study, s.row(q)), style='class:muted'))
  def picture(image, lines=18):
    size = shutil.get_terminal_size()
    drawn = picture_text(image['src'], max(10, size.columns - 6), max(6, min(lines, size.lines - len(q['choices']) - 12)))
    caption = plain(image.get('caption'))
    return HSplit([Label(drawn), *([Label(caption)] if caption else [])]) if drawn else Label('[Picture: ' + (caption or image.get('alt') or 'press p to open it') + ']', style='class:muted')
  shown = [item for i, image in enumerate(q['choiceImages'][j] for j in order if q.get('choiceImages')) if image and (drawn := picture_text(image['src'], 40, 10)) for item in (Label(f'{i + 1}.'), Label(drawn))]
  body += [Label(plain(q['question']), style='bold'), Label('')] + [item for image in pictures_of(q, 'question') for item in (picture(image), Label(''))] + shown + [options, Label('')]
  if exam and told:
    wrong = len(session(s.questions, s.answers))
    body += [Label('✓ Right' if right else 'Skipped' if choice == SKIPPED else '✗ Wrong', style='class:included' if right else 'class:excluded')] + ([Label('✓ ' + texts[key])] if show_key else []) + [Label(f'{len(s.answers) - wrong} right, {wrong} wrong', style='class:muted')]
  elif show_key: body += feedback(s, q, answered, right, guess, list(map(picture, pictures_of(q, 'answer'))))
  keys = {**({'left': 'back'} if go_back else {}), 'right': 'next' if answered else lambda: options.current_value, '0': 'end', **({'5': 'guess', 'g': 'guess'} if can_guess else {}), **({'enter': 'next'} if answered else {}), **({'7': 'skip'} if any(item[1] == 'skip' and item[3] for item in controls) else {} if exam else {'7': 'wrong', '8': 'note'}), **({} if exam or show_key else {'9': 'reveal'}), **({'o': 'overlaps'} if not exam and overlaps(s.data, q) else {}), **({'p': 'picture'} if shown_pictures else {}), **({'6': 'manual', 'm': 'manual'} if show_key and manual_pages(s.data, q) else {})}
  if not answered: keys = {key: value for key, value in keys.items() if key not in '123456789'[:len(texts)]}  # A number picks a choice while there is one with that number.
  first = [button(*item) for item in controls]
  action = view({'today': "Today's session", 'exam': 'Mock exam', 'boss': 'Boss round'}.get(s.mode, 'Practice'), body + ([row(*first)] if first else []) + [row(*tools)], keys=keys, focus=first[0] if answered else options, header=header, deadline=s.started + s.limit if s.limit else None)
  if not answered: s.selected = options.current_value
  return action

def test(data, mode='practice'):
  study = read_study(data)
  questions, exam = pick(data, mode, study), mode == 'exam'
  if not questions: return message('Nothing ready. Change the filters or come back later.')
  s = SimpleNamespace(data=data, mode=mode, study=study, questions=questions, answers=[], times=[], revealed=set(), opened=Counter(), index=0, selected=0, guessing=False, started=time.monotonic(), limit=study['mock']['minutes'] * 60 if exam else 0,
    mock=study['mock'] if exam else None, skipped=0, orders={q['id']: answer_order(q, exam and study['mock']['shuffleAnswers']) for q in questions})
  # An exam can tell you whether you were right, and after a miss also what was right.
  tells = study['mock']['result'] or study['mock']['key'] if exam else study['feedback']
  s.elapsed = lambda: int(time.monotonic() - s.started)
  s.row = lambda q: data['tracking'].setdefault(q['id'], {})
  s.event = lambda i: next((event for event in s.row(questions[i]).get('correct', []) if event['at'] == s.times[i]), {})
  s.passed, s.notice = [], ''
  def pass_over(q):  # Every skip goes into the history.
    if all(other is not q for other in s.passed): s.passed.append(q)
    s.row(q).setdefault('skipped', []).append(now())
  reason, unsaved = '', False
  while 0 <= s.index < len(questions):
    q, answered = questions[s.index], s.index < len(s.answers)
    if not s.row(q).get('viewed'): s.row(q)['viewed'], unsaved = now(), True
    told = answered and tells or s.index in s.revealed
    show_key = told and (not exam or study['mock']['key'] and s.answers[s.index] != q['answer'])
    action = ask(s, q, show_key, told)
    if action == 'reveal': s.revealed.add(s.index)
    elif action == 'picture': open_pictures(pictures_of(q, None if show_key else 'question'))
    elif action == 'manual':
      pages = manual_pages(data, q)  # Pressing m again opens the next page.
      open_link(pages[s.opened[s.index] % len(pages)][1])
      s.opened[s.index] += 1
    elif action == 'overlaps': message(overlaps_text(data, q, s.index in s.revealed or answered and study['feedback']), 'Overlaps')
    elif action == 'wrong': message(review(session(questions, s.answers)), 'Wrong')
    elif action == 'note':
      message('\n'.join(explanation(data, q)) or 'No note.', 'Note')
    elif action == 'guess':
      if not answered: s.guessing = not s.guessing
      else:
        event = s.event(s.index)
        if not event.pop('guess', False): event['guess'] = True
        if s.index == len(s.answers) - 1: requeue(s, q, 'guess' if event.get('guess') else 'right')
        s.notice = save_progress(data)
    elif action in (None, 'end', 'time'):
      if exam and action != 'time' and not confirm('End without saving a score?', 'End'): continue
      if not answered and q['answer'] is not None and all(other is not q for other in [*s.passed, *questions[:len(s.answers)]]):  # Left open without an answer.
        pass_over(q)
        unsaved = True
      reason = 'Time is up.' if action == 'time' else 'Ended early.'
      break
    else:
      if action == 'skip':
        s.skipped, s.guessing, s.selected, unsaved = s.skipped + 1, False, 0, True
        pass_over(q)
        if not study['mock']['skipWrong']:  # It comes back at the end.
          questions.append(questions.pop(s.index))
          continue
        s.answers.append(SKIPPED)
        s.times.append(now())
      elif action != 'back' and not answered:
        record(s, q, s.orders[q['id']][action])
        unsaved = False
        if tells: continue
      if action != 'back' and exam_over(s): break
      s.index += -1 if action == 'back' else 1
      s.selected = 0
  if unsaved or s.notice: s.notice = save_progress(data)
  if s.index < 0: return
  skipped = [q for q in s.passed if not any(other is q and chosen != SKIPPED for other, chosen in zip(questions, s.answers))]
  if s.notice: message(s.notice)
  return results(data, mode, study, questions, s.answers, reason, min(s.elapsed(), s.limit or s.elapsed()), skipped)

def results(data, mode, study, questions, answers, reason, seconds, skipped=()):
  scored, answered = ([q for q in rows if q['answer'] is not None] for rows in (questions, questions[:len(answers)]))
  correct, early, again = right_count(questions, answers), reason == 'Ended early.', 'Again'
  heading, text = 'Ended early' if early else 'Done', f'{correct} of {len(answered)} right.' if answered else 'Nothing answered.'
  if mode == 'today':
    first = {}
    for q, chosen in zip(questions, answers): first.setdefault(q['id'], chosen == q['answer'])
    due, _, count, more = today_plan(data, study)
    if first: text = f"{sum(first.values())} of {len(first)} right first try." + (f" {plural(len(due), 'review')} left." if due else '')
    again = 'Keep going' if more else 'Continue' if due or count else None
  elif mode == 'boss':
    beaten = sum(boss_text(study, data['tracking'].get(key)) == 'Beaten!' for key in {q['id'] for q, chosen in zip(questions, answers) if chosen == q['answer']})
    ready, minis, more = boss_plan(data, study)
    text += f' {beaten} beaten.' if beaten else ''
    again = 'Again' if ready or minis else 'Keep going' if more else None
  elif mode == 'exam' and early: text += ' Not saved.' if answered else ''
  elif mode == 'exam':
    score = {'at': now(), 'right': correct, 'total': len(scored), 'pass': study['mock']['pass'], 'seconds': seconds, **({'tailored': True} if study['mock']['tailor'] else {})}
    data['exams'] = read_scores(data.get('exams')) + [score]
    if notice := save_progress(data): message(notice)
    heading, text = 'Passed' if passed(score) else 'Not passed yet', f"{reason} {correct} right, {sum(chosen != SKIPPED for _, chosen in session(questions, answers))} wrong{f', {len(skipped)} skipped' if skipped else ''}. {-(-len(scored) * score['pass'] // 100)} of {len(scored)} needed.\n\n{score_chart(data)}".strip()
  seen = {q['id']: (q, chosen) for q, chosen in reversed(session(questions, answers)) if chosen != SKIPPED}
  if seen or skipped: text += '\n\n' + review(list(reversed(seen.values())), skipped)
  buttons = ([button(again + ' (Enter)', 'start', 'class:primary')] if again else []) + [button('Home', None)]
  return view(heading, [text_area(text)], buttons, focus=buttons[0])

def streak_text(data, study):
  current, best, today, left, week = streak_info(data, study)
  goal = study['streak']['answers']
  return f"{f'{current}-day streak' if current else 'No streak yet'}  {week}  " + ', '.join(filter(None, ['done today' if today >= goal else f'{today} of {goal} today', f"best {plural(best, 'day')}" if best > current else '']))

def local(at, form='%d %b %Y %H:%M'): return datetime.fromtimestamp(at / 1000).strftime(form)
def tab_row(tabs, current):
  return row(*((tab, ('tab', tab), 'class:primary' if tab == current else '') for tab in tabs))

def history(data):
  tab, notes, kinds = 'Answers', False, set()
  while tab:
    scores = tab == 'Mock exams' and read_scores(data.get('exams'))
    area = text_area(score_chart(data) if tab == 'Mock exams' else history_text(data, notes, kinds))
    action = view('History', [tab_row(('Answers', 'Mock exams'), tab), area], ([('Clear scores', 'clear', 'class:excluded')] if scores else []) + ([(('✓' if on else ' ') + text, action) for text, action, on in ((' Only wrong', 'wrong', 'wrong' in kinds), (' Only skipped', 'skipped', 'skipped' in kinds), (' Show explanations', 'notes', notes))] if tab == 'Answers' else []) + [('Close', None)], focus=area)
    if action == 'clear' and confirm('Clear scores on all devices?', 'Clear scores'):
      mark_reset(data, 'exams')
      data['exams'] = []
      data.change(progress=True)
    notes = notes != (action == 'notes')
    if action in ('wrong', 'skipped'): kinds ^= {action}
    tab = action[1] if isinstance(action, tuple) else tab if action in ('clear', 'notes', 'wrong', 'skipped') else None

def options(data, tab='Study'):
  """Settings has a Study tab and a Sync tab, like the web app. """
  while tab:
    if tab == 'Study':
      with HANDS: tab = options_form(data)
    else: tab = settings()

def score_chart(data):
  scores = read_scores(data.get('exams'))[-30:]
  return '\n'.join(f"{local(read_time(s['at']))}  {bar(s['right'], s['total'])}  {100 * s['right'] // s['total']:3}% ({s['right']}/{s['total']})  {'passed' if passed(s) else 'not passed'}{', tailored' if s.get('tailored') else ''}" for s in scores) or 'No mock exams yet.'

def skips(row):
  """When a question was skipped. One you only looked at counts too, from before each skip was recorded."""
  row = row or {}
  return [read_time(at) for at in row.get('skipped') or ([row['viewed']] if unanswered(row) and row.get('viewed') else []) if valid_time(at)]

def history_text(data, notes=False, kinds=()):
  """All answers and skips, newest first. `kinds` limits the list to wrong ones, skipped ones, or both."""
  days, questions = defaultdict(list), {q['id']: q for q in data.questions}
  for key, tracked in data['tracking'].items():
    if key in questions:
      for at, result, answer in attempts(tracked) + [(at, 'skipped', None) for at in skips(tracked) if questions[key]['answer'] is not None]: days[add_days(at, 0)].append((at, result, answer, questions[key]))
  text, answers = [], [event for events in days.values() for event in events if event[1] != 'skipped']
  right, total = sum(event[1] != 'wrong' for event in answers), len(answers)
  for day, events in sorted(days.items(), reverse=True):
    count = sum(event[1] != 'skipped' for event in events)
    correct = sum(event[1] not in ('wrong', 'skipped') for event in events)
    shown = sorted((event for event in events if not kinds or event[1] in kinds), key=lambda event: -event[0])
    if shown: text.append(local(day, '%a %d %b %Y') + (f": {correct} of {count} right, total {right} of {total}" if count else ''))
    right, total = right - correct, total - count
    for at, result, answer, q in shown:
      text.append(f"  {local(at, '%H:%M')} {'✗' if result == 'wrong' else '»' if result == 'skipped' else '✓'} {plain(q['question'])}" + (f"\n          You chose: {choice_texts(q)[q['choices'].index(answer)] if answer in q['choices'] else answer}" if result == 'wrong' else f"\n          Skipped. {details(q)}" if result == 'skipped' else ' (lucky guess)' if result == 'guess' else ''))
      if notes: text += ['          ' + line.replace('\n', '\n          ') for line in explanation(data, q)]
  return '\n'.join(text) or ('Nothing here.' if kinds else 'No answers yet.')

def ready_text(data, study):
  topics = defaultdict(Counter)
  for q in study_pool(data):
    tracked = data['tracking'].get(q['id'])
    name = ((q.get('topic') or '').strip() or 'No topic').replace('_', ' ')
    count = topics[name[0].upper() + name[1:].lower()]
    count['total'] += 1
    count['score'] += readiness(study, tracked)
    count['started'] += bool(attempts(tracked)) and right_days(tracked) < study['readyDays']
  lines = [f"{bar(count['score'], count['total'])}  {round(count['score'], 1):g} of {count['total']} ready, {count['started']} started  {name}" for name, count in sorted(topics.items(), key=lambda item: item[1]['score'] - item[1]['total'])]
  return f"Ready means right on {plural(study['readyDays'], 'day')} with no miss since.\n\n" + '\n'.join(lines)

def setting_text(study, path): return ', '.join(value) if isinstance(value := setting(study, path), list) else '' if value is None else value
def options_form(data, rules=RULES, title='Settings'):
  """Change your study settings, or with EXAM_RULES the open deck's mock exam. Yes-or-no settings are buttons."""
  study, notice, tabs = read_study(data), '', [tab_row(('Study', 'Sync'), 'Study')] if rules is RULES else []
  flags, rest = [rule for rule in rules if rule[2] == 'flag'], [rule for rule in rules if rule[2] != 'flag']
  show = lambda source: ({rule[0]: setting_text(source, rule[1]) for rule in rest}, {path: setting(source, path) for _, path, _ in flags})
  fields, on = show(study)
  shown = lambda: ([getattr(field, 'text', str(field)) for field in fields.values()], dict(on))
  before = shown()
  while (action := form(title, fields, [('Save', 'save', 'class:primary'), ('Defaults', 'defaults'), ('Close', None)], notice, tabs + [row(*(button(('✓ ' if on[path] else '✗ ') + label, path) for label, path, _ in flags[i:i + 2])) for i in range(0, len(flags), 2)])) or not keeps_edits(before, shown()):
    if action is None: continue
    if isinstance(action, tuple):
      if keeps_edits(before, shown()): return action[1]
      continue
    if action in on:
      on[action] = not on[action]
      continue
    if action == 'defaults':
      fields, on = show({**read_study({'metadata': data['metadata']}), 'exam': study['exam']})
      continue
    changed, notice = deepcopy(study), ''
    for path, value in on.items(): setting(changed, path, value)
    for rule in rest:
      text = fields[rule[0]].text.strip()
      value = (None if text == '' and rule[2] == 'skips' else int(text) if re.fullmatch(r'\d+', text, re.A) else MISSING) if len(rule) == 4 or rule[2] == 'skips' else [part.strip() for part in text.split(',') if part.strip()] if rule[2] == 'waits' else text
      if not fits(rule, value):
        notice = f"{rule[0][0].upper() + rule[0][1:]}: " + (f'use a whole number from {rule[2]} to {rule[3]}.' if len(rule) == 4 else {'date': 'use a date such as 2027-01-31, or leave it blank.', 'period': 'use week or month.', 'skips': 'use a whole number up to 500, or leave it blank.'}.get(rule[2], 'use waits such as 5h or 1d.'))
        break
      setting(changed, rule[1], value)
    needed = -(-changed['mock']['count'] * changed['mock']['pass'] // 100)
    if not notice and rules is EXAM_RULES and 0 < changed['mock']['endRight'] < needed: notice = f'End at this many right: use 0 or at least {needed}, the number needed to pass.'
    if not notice: return save_study(data, changed)

RESERVED_NAMES = {'DB', 'CON', 'PRN', 'AUX', 'NUL', *(f'{port}{n}' for port in ('COM', 'LPT') for n in range(10))}
def files_folder(): return Path(__file__).resolve().parent
def deck_name(text):  # As a file name.
  return '' if (name := re.sub(r'[^\w .-]', '', str(text or ''))[:80].strip(' .')).split('.')[0].upper() in RESERVED_NAMES else name
FILES = {}  # What each file says about its deck and the PDFs it uses, by version of the file.
def deck_facts(path):
  """(ID, name, whether it is the demo) of a deck file. The demo stays on this computer."""
  version = version_of(path)
  if FILES.get(path, (None,))[0] != version:
    facts, sources = None, []
    with suppress(json.JSONDecodeError, UnicodeDecodeError, KeyError, TypeError, AttributeError):
      raw = read_json(path)
      if raw.get('files'):
        with suppress(ValueError, OSError), locked(path):  # A saved copy was put here as it is.
          keep_sources(raw)
          write_file(path, to_json(raw) + '\n')
          version = version_of(path)
      metadata = raw['metadata']
      sources = [*sources_of(metadata).values()]
      if isinstance(raw['questions'], list): facts = metadata['deck'] if hex32(metadata.get('deck')) else '', str(metadata.get('title') or ''), metadata.get('demo') is True
    FILES[path] = version, facts, sources
  return FILES[path][1]
def is_demo(path): return path.exists() and bool(facts := deck_facts(path)) and facts[2]
def deck_files():
  """Each deck is a database file next to this script. Return each file's deck ID, or '' without one. A backup of a deck that is here already doesn't count."""
  found = {}
  for path in sorted(files_folder().glob('*.json'), key=lambda path: (path != BANK, path)):
    if path.name.startswith('practice-') and path != BANK: continue  # Saved copies and linked files.
    try: facts = deck_facts(path)
    except FileNotFoundError: continue
    if facts and not (facts[0] and facts[0] in found.values()): found[path] = facts[0]
  return found
def known_decks(): return {identity: deck for identity, deck in (read_ui().get('decks') or {}).items() if hex32(identity) and valid_deck(deck)}  # The last change to each deck's name, made here or received.
def note_deck(identity, name, **state):
  """Remember a change to a deck, so the next sync makes it everywhere."""
  known = known_decks()
  if identity: save_ui(decks={**known, identity: {'name': name, 'updated': max(clock(), known.get(identity, {}).get('updated', 0) + 1), **state}})
def deck_title(path=None):
  path = path or BANK
  identity, title, _ = (path.exists() and deck_facts(path)) or ('', '', False)
  return known_decks().get(identity, {}).get('name') or title or path.stem

def rename_deck(path, name):
  """Give a deck another name. Its file stays where it is."""
  with locked(path):
    raw = read_json(path)
    raw['metadata']['title'] = name
    write_database(path, Store(raw))
  note_deck(deck_facts(path)[0], name)

def delete_deck(path):
  require(path.resolve() != BANK.resolve(), 'Open another deck first, then delete this one.')
  title, identity = deck_title(path), deck_files().get(path)
  if not confirm(f"Delete “{title}” and its progress{' on all devices' if identity else ''}?", 'Delete'): return
  note_deck(identity, title, deleted=True)
  patiently(Path.unlink, path)

def open_deck():
  global BANK
  files = list(deck_files())
  field = text_field()
  picker = choices([deck_title(path) + (' (open)' if path.resolve() == BANK.resolve() else '') for path in files])
  picked = lambda text, action, style='': button(text, lambda: (action, picker.current_value), style)
  action = view('Decks', [Label('Decks are .json files in this folder. Sync shares them with your other devices, except the demo.'), Label(''), picker, Label(''), Label('Name for a new or renamed deck'), field],
    [('Questions', 'edit'), ('Tags', 'tags'), ('Sources and PDFs', 'links'), ('Mock exam', 'exam'), ('New', 'new', 'class:primary'), picked('Rename', 'rename'), picked('Delete', 'delete', 'class:excluded'), ('Close', None)], focus=picker)
  if action is None: return None
  if action in ('edit', 'tags', 'links', 'exam'):
    if action == 'exam': options_form(Store(), EXAM_RULES, 'Mock exam')
    elif action == 'links': edit_links()
    else: edit_bank(action == 'tags')
    return Store()
  if isinstance(action, tuple):
    action, path = action[0], files[action[1]]
    if action == 'delete': return delete_deck(path)
  name = field.text.strip()[:80]
  if action in ('new', 'rename'): require(name, 'Enter a new deck name.')
  if action == 'rename':
    rename_deck(path, name)
    return Store()
  if action == 'new':
    write_deck(path := new_file(name), {'metadata': {'title': name, 'deck': (identity := uuid4().hex)}, 'questions': []})
    note_deck(identity, name)
  else: path = files[action]
  loaded = read_deck(path)
  BANK = path
  save_ui(open=path.name)
  return loaded

SHOWN = {'Unviewed': 'New', 'Started': 'In progress', 'started': 'in progress', 'Correct': 'Right', 'correct': 'right'}  # Shorter names on screen. Saved filters keep the long ones.

def is_skipped(q, row):
  """Seen or skipped but never answered, so an answer takes the question out. Resetting "skipped" makes those questions new again."""
  return unanswered(row) and bool(row.get('skipped') or row.get('viewed') and q['answer'] is not None)
def source_names(q): return {source['name'] for source in q.get('sources', []) if source.get('name')} | PICKED.get(q['id'], set())
def filters_for(q, tracking, days=STUDY['readyDays']):
  row = tracking.get(q['id'], {})
  guess = {('history', 'Guess')} if any(event.get('guess') for event in row.get('correct', [])) else set()
  if is_skipped(q, row): guess.add(('history', 'Skipped'))
  if q['answer'] is not None and attempts(row) and right_days(row) < days: guess.add(('history', 'Started'))
  return guess | {('history', title) for title, field, present in HISTORY if field != 'skipped' and bool(row.get(field)) == present} | {('tag', t) for t in q.get('tags', [])} | {('source', name) for name in source_names(q)}

RESETS = (('Unviewed', 'viewed'), ('Started', 'started'), ('Skipped', 'skipped'), ('Correct', 'correct'), ('Guess', 'guess'), ('Wrong', 'wrong'))
UNIQUE = ('tag', 'Unique')
TAG_ORDER = ('Unique', 'Overlapping', 'AI', 'Unreliable')  # These come first, or those the deck names under `tag_order`. The others follow by name.
def unique_only(questions, tracking):
  """Keep one question from each overlapping group: the one started first, or else the first in the deck."""
  best, began = {}, lambda q: (attempts(tracking.get(q['id'])) or [(float('inf'),)])[0][0]
  for q in questions:
    group = q.get('overlap')
    if group and (group not in best or began(q) < began(best[group])): best[group] = q
  return [q for q in questions if not q.get('overlap') or best[q['overlap']] is q]

def pool(bank, included=(), excluded=EXCLUDED, tracking=None, days=STUDY['readyDays']):
  included, excluded, tracking = set(included), set(excluded), tracking or {}
  if UNIQUE in included | excluded:
    found = pool(bank, included - {UNIQUE}, excluded - {UNIQUE}, tracking, days); kept = {q['id'] for q in unique_only(found, tracking)}
    return [q for q in found if (q['id'] in kept) == (UNIQUE in included)]
  groups = [group for kind in ('history', 'tag', 'source') if (group := {pair for pair in included if pair[0] == kind})]
  return [q for q in bank if not (excluded & (filters := filters_for(q, tracking, days))) and all(filters & group for group in groups)]

def in_sources(bank, included, excluded):
  """The questions from the sources you picked. Progress and Tags only look at these."""
  return pool(bank, *({pair for pair in pairs if pair[0] == 'source'} for pairs in (included, excluded)))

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

def every_deck(data):
  """The open deck, then the others. One that can't be read stays out."""
  decks = [data]
  for path in deck_files():
    if path.resolve() != data.path.resolve():
      with suppress(ValueError, OSError): decks.append(read_deck(path))
  return decks
def tag_text(decks, tag): return next((text for deck in decks if (text := deck.definitions.get(tag))), '')
def tag_uses(decks): return {tag: [sum(tag in q.get('tags', []) for q in deck.questions) for deck in decks] for tag in sorted({tag for deck in decks for tag in tag_names(deck)})}
def with_tags(decks, data, tags):
  """The changes that give tags new to this deck the description they have in another."""
  return {('tag', tag): text for tag in tags if tag not in data.definitions and (text := tag_text(decks, tag))}
def change_tag(decks, old, new, description):
  """A tag changes in every deck that has it. Without a new name it goes."""
  for deck in decks:
    if tag := old if old in tag_names(deck) else new if new in tag_names(deck) or deck is decks[0] and old is None else None:
      changes = {('question', q['id']): {**q, 'tags': replace_tag(q['tags'], old, new)} for q in deck.questions if old is not None and old != new and old in q.get('tags', [])}
      texts = {name: description if name == new else None for name in {tag, new} if name}
      deck.change({**changes, **{('tag', name): text for name, text in texts.items() if deck.definitions.get(name) != text or name not in deck.definitions}})
      before = load_filters(deck)
      after = tuple(set(replace_tag(values, ('tag', old), ('tag', new) if new is not None else None)) for values in before)
      if before != after: save_filters(deck, *after)

HELP = """Deck: the open deck. Decks lists them, makes and renames them, edits questions, tags and links, and sets the mock exam's rules.
Today's session: start here each day. Reviews come first, then new questions.
Practice all, Mock exam, Boss round: practice everything, sit a mock exam, or replay misses. A question you skipped is a mini boss: one right answer beats it.
Streak and Ready: your streak and how ready you are.
History, Settings, Sync: past answers and scores, settings, and syncing. Once a device is added in Settings, changes sync by themselves.
Filters: choose one to include it, again to exclude, again to clear. Unique keeps one question from each overlapping group, or leaves only the others. In progress: started, but not ready yet. The Filters button hides or shows them.
Clear selection clears your included filters. Reset erases one kind of record on every device.
In a quiz: the numbers answer, Enter moves on, 5 marks a guess, 6 opens the manual and then its next page, 8 shows the note, o lists overlapping questions, 9 reveals the answer, 0 ends.
Move with Tab or the arrow keys. Esc goes back."""

def home(data, notice='', work=None):
  study, tracking = read_study(data), data['tracking']
  included, excluded = load_filters(data)
  chosen, everywhere = in_sources(data.questions, included, excluded), Counter(tag for q in data.questions for tag in filters_for(q, tracking, study['readyDays']))
  counts = Counter(tag for q in chosen for tag in filters_for(q, tracking, study['readyDays']) if tag[0] != 'source') + Counter({tag: number for tag, number in everywhere.items() if tag[0] == 'source'})
  viewed = Counter(('source', name) for q in data.questions if tracking.get(q['id'], {}).get('viewed') for name in source_names(q))
  repeats = any(q.get('overlap') for q in data.questions)
  if repeats: counts[UNIQUE] = len(unique_only(chosen, tracking))
  order = data['metadata'].get('tag_order')
  if not list_of(order, lambda tag: isinstance(tag, str)): order = TAG_ORDER
  groups = [('Progress', [('history', title) for title in ('Unviewed', 'Started', 'Skipped', 'Correct', 'Guess', 'Wrong')]), ('Tags', [('tag', tag) for tag in sorted({*tag_names(data), *(['Unique'] if repeats else [])}, key=lambda tag: (order.index(tag) if tag in order else len(order), tag))]), ('Sources', sorted(tag for tag in counts if tag[0] == 'source'))]
  count, questions = len(pool(data.questions, included, excluded, tracking, study['readyDays'])), study_pool(data)
  due, _, fresh, more = today_plan(data, study, questions)
  bosses, minis, extra = boss_plan(data, study, questions)
  ready = sum(readiness(study, tracking.get(q['id'])) for q in questions if q['id'] in tracking)
  control = lambda text, value, style='', enabled=True: button(text, value, style, enabled and not work)
  def sync_text():
    done, total = SYNCER.step[1:]
    if work or SYNCER.busy: return f'Syncing {100 * done // total}%' if total > 8 else 'Syncing ' + '|/-\\'[int(time.monotonic() * 6) % 4]
    return 'Not synced' if SYNCER.error and SYNCER.on() else 'Sync'
  sync_control = Label(sync_text) if work else control(lambda: sync_text().center(12), 'sync')
  if work: sync_control.window.content.focusable = Condition(lambda: True)
  reviews = min(len(due), study['maxReviews'])
  days = round((exam_time(study['exam']) - add_days(clock(), 0)) / DAY) if study['exam'] else -1
  columns = shutil.get_terminal_size().columns - 5
  first = control(f"Today's session{' (Enter)' * (columns > 50)}: " + ', '.join(filter(None, [reviews and (f'{reviews} of ' if reviews < len(due) else '') + plural(len(due), 'review'), fresh and f'{fresh} new'])) if reviews or fresh else f'Done today. {len(more)} more? (Enter)' if more else 'No questions match', 'today', 'class:primary', bool(reviews or fresh or more))
  line = lambda: Label('─' * columns, style='class:muted')
  body = [Label(notice, style='bold')] if notice else []
  body += [row(Label('Deck: ' + deck_title(), style='bold', dont_extend_width=True), control('Decks', 'decks'), control('Help', 'help')), first,
    row(control(f'Practice all: {count}', 'practice', enabled=bool(count)), control(f"{'Tailored' if study['mock']['tailor'] else 'Mock'} exam: {min(len(one_per_group(questions)), study['mock']['count'])}", 'exam', enabled=bool(questions)),
      control('Boss round: ' + ', '.join(f'{len(rows)} {word}' for rows, word in ((bosses, 'ready'), (minis, 'mini')) if rows) if bosses or minis else f'Boss round: done today. {min(len(extra), study["boss"]["size"])} more?' if extra else 'Boss round: none yet', 'boss', enabled=bool(bosses or minis or extra))),
    line(), Label(streak_text(data, study) + (f". Exam in {plural(days, 'day')}" if days > 0 else '. Exam today' if days == 0 else '')),
    row(control(f"{int(100 * ready / len(questions) + 1e-9)}% ready  {bar(ready, len(questions))}  {round(ready, 1):g} of {plural(len(questions), 'question')}" if questions else 'Readiness: no questions', 'ready', enabled=bool(questions))),
    line(), row(control('History'.center(12), 'history'), control('Settings'.center(12), 'options'), sync_control),
    line()]
  # The filters fold away, and this device remembers how they were left. They start open.
  unfolded = filters_open()
  body.append(row(control(f"{'▾' if unfolded else '▸'} Filters", 'fold'), *([Label([('', 'Once to '), ('class:included', ' ✓ include '), ('', ', twice to '), ('class:excluded', ' ✗ exclude ')], dont_extend_width=True)] if unfolded else [])))
  if unfolded: body.append(
    row(control('Clear selection', ('filter', None), enabled=bool(included)), *(control('Reset ' + SHOWN.get(field, field), ('reset', field), 'class:excluded', everywhere['history', title] != (len(data.questions) if field == 'viewed' else 0)) for title, field in RESETS)))
  # Every filter gets the same width so names and counts line up in columns.
  for title, tags in groups if unfolded else []:
    across = 5 if title == 'Progress' and columns >= 100 else max(1, columns // 36)  # Progress fits on one line.
    width = columns // across - (17 if title == 'Sources' else 12)
    if tags: body += [Label(''), Label(f" {title}{' (% viewed)' if title == 'Sources' else ''} ".center(columns, '─'), style='class:muted')]
    for start in range(0, len(tags), across):
      body.append(row(*(control(f"{'✓' if tag in included else '✗' if tag in excluded else ' '} {name if len(name) <= width else name[:width - 1] + '…':<{width}}{f' {100 * viewed[tag] // counts[tag]:>3}%' if title == 'Sources' else ''} {counts[tag]:>5}", ('filter', tag), 'class:included' if tag in included else 'class:excluded' if tag in excluded else '') for tag in tags[start:start + across] for name in [SHOWN.get(tag[1], tag[1]) if tag[0] == 'history' else tag[1]])))
  return view(deck_title(), body, [] if work else [('Exit', None)], focus=sync_control if work else first if reviews or fresh or more else None, work=work, home=not work)

def as_fields(values): return {key: value if isinstance(value, TextArea) else text_field(*(value if isinstance(value, tuple) else [value])) for key, value in values.items()}
def form(title, fields, actions, notice='', extra=()):
  fields.update(as_fields(fields))
  return view(title, [*extra, *(item for key, field in fields.items() for item in (Label(key[0].upper() + key[1:]), field)), notice_line(notice)], actions, focus=next(iter(fields.values()), None))

def path_dialog(title, default):
  field = text_field(default)
  if form(title, {'path': field}, [(title, True), ('Close', None)]):
    require(nonblank(field.text), 'Choose a file.')
    return typed_path(field.text).resolve()

def valid_picture(image):
  return image is None or isinstance(image, dict) and isinstance(image.get('src'), str) and bool(re.match(r'data:image/(svg\+xml|png|jpeg|webp|gif)[;,]', image['src'])) and all(isinstance(image.get(key, ''), str) for key in ('alt', 'caption')) and image.get('when') in (None, 'question', 'answer')

def validate(q, allow_blank_tags=False):
  choices, answer, tags = q.get('choices'), q.get('answer'), q.get('tags', [])
  require(all(nonblank(q.get(key)) for key in ('id', 'question')), 'A question needs an ID and text.')
  require(list_of(choices, nonblank) and len(choices) >= 2 and len({' '.join(c.split()).lower() for c in choices}) == len(choices), 'Use at least 2 distinct, nonblank choices.')
  require('answer' in q and (answer is None or type(answer) is int and answer in range(len(choices))), 'The answer must be the number of a choice, or blank.')
  require(list_of(tags, lambda t: isinstance(t, str) and (allow_blank_tags or t.strip())) , 'Tags must be nonblank text.')
  checks = q.get('validation')
  require(valid_picture(q.get('image')) and list_of(q.get('images', []), lambda image: image and valid_picture(image)) and list_of(q.get('choiceImages', []), valid_picture), 'A picture needs image data and a text description.')
  require(all(isinstance(q.get(key, ''), (str, type(None))) for key in ('topic', 'note', 'overlap')), 'Topic, note, and overlap must be text.')
  require(isinstance(checks, dict) and list_of(checks.get('pages', []), lambda page: type(page) in (int, float)) and list_of(checks.get('references', []), lambda row: isinstance(row, dict)), 'Validation pages must be numbers.')
  require(list_of(checks.get('pointers', []), lambda row: isinstance(row, dict) and isinstance(row.get('text', ''), str) and (type(row.get('page')) in (int, float) or valid_link(row.get('url')))), 'A place needs a manual page, an https link or a PDF on this computer.')
  require('quote' not in checks or isinstance(checks['quote'], dict) and type(checks['quote'].get('page')) in (int, float) and isinstance(checks['quote'].get('text'), str), 'A quote needs a page and text.')
  require(list_of(q.get('sources'), lambda source: isinstance(source, dict) and isinstance(source.get('url'), str) and isinstance(source.get('name'), (str, type(None)))), 'A question needs sources with URLs.')

def read_tags(text):
  return list(dict.fromkeys(tag.strip() for tag in text.split(',') if tag.strip()))

def change_many(data, decks, names):
  """Tag, move or delete many questions, or make them new again. Returns what to say about it."""
  ids, count = set(names), plural(len(names), 'question')
  others = [(path, deck_title(path)) for path, identity in deck_files().items() if identity and path.resolve() != data.path.resolve()]
  fields, notice = {'add tags': '', 'remove tags': ''}, ''
  while True:
    fields = as_fields(fields)
    action = form('Change ' + count, fields, [('Save tags', 'tags', 'class:primary'), ('Make new again', 'reset'), *[(f'Move to {title}', ('move', path)) for path, title in others], ('Delete', 'delete', 'class:excluded'), ('Cancel', None)], notice, [Label('Tags in all decks: ' + (', '.join(tag_uses(decks)) or 'none') + '. Separate them with commas.')])
    if action is None: return ''
    chosen = [q for q in data.questions if q['id'] in ids]
    if action == 'tags':
      add, remove = (read_tags(fields[key].text) for key in ('add tags', 'remove tags'))
      changes = {('question', q['id']): {**q, 'tags': tags} for q in chosen if (tags := list(dict.fromkeys([tag for tag in q.get('tags', []) if tag not in remove] + add))) != q.get('tags', [])}
      if not changes:
        notice = 'This changes nothing.'
        continue
      data.change({**with_tags(decks, data, add), **changes})
      return f"Changed {plural(len(changes), 'question')}."
    if action == 'reset':
      if not confirm(f'Make {count} new again, on all devices? This erases their answers.', 'Erase'): continue
      now = clock()
      for key in ids & data['tracking'].keys(): data['tracking'][key] = {'reset': [max(now, (data['tracking'][key].get('reset') or [0])[0] + 1), now]}
      data.change(progress=True)
      return 'Done.'
    if action == 'delete':
      if not confirm(f'Delete {count} and their progress on all devices?', 'Delete'): continue
      data.change({('question', key): None for key in ids})
      return f'Deleted {count}.'
    move_questions(data, decks, chosen, action[1])
    return f'Moved {count} to {deck_title(action[1])}.'

def move_questions(data, decks, chosen, path):
  """Moved questions take their progress, tags, sources and embedded PDFs along. The other deck is written first, so nothing is lost if that fails."""
  target, manual = read_deck(path), data['metadata'].get('manual') or {}
  taken, moved, files = {q['id'].lower() for q in target.questions}, {}, {}
  for q in chosen:
    # Pages of this deck's own manual, and its hand-picked sets, need their full names elsewhere.
    places, picked = places_of(q), [name for name, keys in (data['metadata'].get('sets') or {}).items() if q['id'] in keys]
    new = {**q, 'id': 'LOCAL-' + uuid4().hex.upper() if q['id'].lower() in taken else q['id'], 'sources': [*q.get('sources', []), *({'name': name, 'url': '', 'collection': True} for name in picked)]}
    if any(not place.get('url') for place in places):
      full = lambda place: {'url': place.get('url') or f"{manual['url']}#page={place['page'] + (manual.get('page_offset') or 0):g}", **({'text': place['text']} if place.get('text') else {})}
      new['validation'] = {**{key: value for key, value in q['validation'].items() if key != 'quote'}, 'pointers': [full(place) for place in places if place.get('url') or manual.get('url')]}
    for place in places:
      link = split_page(place['url'])[0] if place.get('url') else manual_link(manual)
      if link and (source := source_of(data, link)): files[source_key(manual, link)] = source
    moved[q['id']] = new
  there = target['metadata'].get('manual') or {}
  fresh = {link: source for link, source in files.items() if link not in (there.get('files') or {})}
  target.change({**with_tags(decks, target, [tag for q in chosen for tag in q.get('tags', [])]), **{('question', q['id']): q for q in moved.values()}}, manual={**there, 'files': {**(there.get('files') or {}), **fresh}, 'edited': max(clock(), (there.get('edited') or 0) + 1)} if fresh else None)
  target['tracking'].update({new['id']: data['tracking'][key] for key, new in moved.items() if key in data['tracking']})
  target.change(progress=True)
  data.change({('question', key): None for key in moved})

def replace_tag(values, old, new):
  return list(dict.fromkeys(new if tag == old else tag for tag in values if tag != old or new is not None))

def edit_bank(tag=False):
  data = Store()
  decks = every_deck(data)
  old = next(iter(tag_uses(decks)), None) if tag else next((q['id'] for q in data.questions), None)
  fields, notice, texts = None, '', lambda: [field.text for field in fields.values()]
  query = text_field()
  while True:
    uses = tag_uses(decks) if tag else {}
    records = {name: tag_text(decks, name) for name in uses} if tag else {q['id']: q for q in data.questions}
    names = list(uses) if tag else [key for key, q in records.items() if query.text.casefold() in json.dumps(q, ensure_ascii=False).casefold()]
    labels = [f"{name}  {plural(sum(counts), 'question')}" + (f' in {sum(map(bool, counts))} decks' if sum(map(bool, counts)) > 1 else '') for name, counts in uses.items()] if tag else [key + '  ' + records[key]['question'].replace('\n', ' ') for key in names]
    picker = choices(labels, names.index(old) if old in names else 0) if names else Label('No tags.' if tag else 'No questions found.')
    if names: picker.window.height = Dimension(max=6)
    fresh = fields is None
    if fresh:
      if tag: fields = {'name': old or '', 'description': (records.get(old, ''), 4)}
      else:
        q = records.get(old, {})
        fields = dict(id=old or '', question=(q.get('question', ''), 2), choices=('\n'.join(text.replace('\n', '\n  ') for text in q.get('choices', ['', ''])), 4), answer='' if q.get('answer') is None else str(q['answer'] + 1), topic=q.get('topic', ''), tags=', '.join(q.get('tags', [])), note=(q.get('note', ''), 4), pictures='', **{'sidebar sources': (sources_text(data, q), 3)})
    label = 'tag' if tag else 'question'
    actions = [('New' if tag else 'New question', 'new'), ('Save ' + label, 'save'), button('Delete ' + label, 'delete', enabled=old is not None), ('Close', None)]
    extra = [picker] if tag else [Label('Search'), query, button('Find', 'find'), picker, Label('Choices: one per line. Start a line with two spaces to continue the choice above it. Answer: choice number, or blank for Unscored.'), Label('Sidebar sources: one per line, as link | page | words to highlight. An embedded PDF goes by its name, such as Manual.pdf. Embed PDFs under Decks, Sources and PDFs.'), Label(f"Pictures: type file paths to add, with ; between them, or none to remove all. Now: {len(pictures_of(records.get(old, {})))}.")]
    if not tag: actions[-1:-1] = [('Add pictures from a folder', 'pictures'), *([(f'Change all {len(names)} found', 'all')] if names else [])]
    fields = as_fields(fields)
    if fresh: before = texts()
    action = form('Tags' if tag else 'Questions', fields, actions, notice, extra)
    if action is None or isinstance(action, int) or action in ('new', 'find', 'pictures', 'all'):
      if not keeps_edits(before, texts()): continue
    if action is None: return
    if isinstance(action, int) or action in ('new', 'find'):
      old = names[action] if isinstance(action, int) else next(iter(names), None) if action == 'find' else None
      fields, notice = None, ''
      continue
    notice = ''
    try:
      if action == 'all':
        notice, fields = change_many(data, decks, names), None
        if old not in {q['id'] for q in data.questions}: old = next((q['id'] for q in data.questions), None)
        continue
      if action == 'pictures':
        folder = text_field()
        if form('Add pictures', {'folder': folder}, [('Add', True, 'class:primary'), ('Close', None)], extra=[Label('Name each picture after its question ID, such as Q1.png.')]):
          notice = add_pictures(data, folder.text)
          fields = None
        continue
      elif tag:
        new, description = (None, None) if action == 'delete' else (fields['name'].text.strip(), fields['description'].text.strip())
        require(new is None or new and ',' not in new and (old is not None or new not in names), 'Enter a new tag name, without commas.')
        if new in names and new != old:
          if not confirm(f'Merge tag "{old}" into "{new}"?', 'Merge'): continue
          if description == records.get(old, ''): description = records.get(new, '')
        if new is None and not confirm(f'Delete tag "{old}" from all questions in all decks?', 'Delete'): continue
        if new == old and description == records.get(old, ''): continue
        change_tag(decks, old, new, description)
        old, fields = new, None
      elif action == 'save' or confirm('Delete this question?', 'Delete'):
        q = None
        if action == 'save':
          q = deepcopy(records.get(old) or dict(id='LOCAL-' + uuid4().hex, sources=[], validation={'status': 'not_checked'}))
          q.update({key: field.text.strip() for key, field in fields.items() if key not in ('pictures', 'sidebar sources') and (key != 'id' or field.text.strip())})
          require(not any(row['id'].lower() == q['id'].lower() and row['id'] != old for row in data.questions), 'Another question has this ID.')
          if typed := fields['pictures'].text.strip():
            kept, paths = pictures_of(q), [path for path in typed.split(';') if path.strip()]
            set_pictures(q, [] if typed.lower() == 'none' else kept + [{'src': load_picture(path, picture_room(len(kept) + len(paths)))} for path in paths])
            require(len(pictures_of(q)) < 2 or sum(len(image['src']) for image in pictures_of(q)) <= 56000, 'These pictures are too large together. Remove some or use smaller ones.')
          q['choices'] = [text for part in re.split(r'\n(?=\S)', q['choices']) if (text := part.replace('\n  ', '\n').strip())]
          q['answer'] = int(q['answer']) - 1 if q['answer'].isdecimal() else q['answer'] or None
          q['tags'] = read_tags(q['tags'])
          if q['choices'] != records.get(old, {}).get('choices'): q.pop('choiceImages', None)
          if (typed := fields['sidebar sources'].text.strip()) != sources_text(data, q).strip(): q['validation'] = {**q['validation'], 'pointers': read_sources(data, typed)}
          validate(q)
          if old in records and any(q[key] != records[old][key] for key in ('question', 'choices', 'answer')):
            reminder = 'Edited locally. Recheck the answer.'
            q.update(validation={key: value for key, value in {**q['validation'], 'status': 'not_checked'}.items() if key != 'quote'}, note=q['note'] if reminder in q['note'] else (q['note'] + '\n' + reminder).strip())
        filled = lambda q: q and {**q, **{key: q.get(key) or empty for key, empty in (('topic', ''), ('note', ''), ('tags', []))}}  # An empty one is the same as none.
        if filled(q) != filled(records.get(old)): data.change({**(with_tags(decks, data, q['tags']) if q else {}), **({('question', old): None} if old else {}), **({('question', q['id']): q} if q else {})}, renamed=(old, q['id']) if q and old and q['id'] != old else None)
        old, fields = q['id'] if q else None, None
    except Exception as error: notice = str(error)

# A PDF on this computer is typed as C:\\folder\\file.pdf and stored as a file:/// address, like in the web app.
# A PDF without a web address goes by its file name. It's stored under an address that never leads anywhere, also like in the web app.
OWN_PDF = 'https://embedded.invalid/'
def no_web(link): return link.lower().startswith(('file:///', OWN_PDF))
def readable_link(link):
  if link.startswith(OWN_PDF): return unquote_to_bytes(link[len(OWN_PDF):]).decode(errors='replace')
  return unquote_to_bytes(link[8:]).decode(errors='replace').replace('/', '\\') if no_web(link) else link
def stored_link(typed):
  path = re.sub(r"""^["']|["']$""", '', typed.strip())
  if re.fullmatch(r'[^\\/:]+\.pdf', path, re.I): return OWN_PDF + quote(path, safe="!~*'()")
  return 'file:///' + quote(path.replace('\\', '/'), safe="/;,:@&=+$-_.!~*'()") if re.match(r'[A-Za-z]:[\\/]', path) else path
def source_key(manual, link):
  """The manual's copy on this computer and its web address share one PDF."""
  return manual['url'] if manual and manual.get('url') and link == manual.get('local') else link
def source_of(data, link): return sources_of(data['metadata']).get(source_key(data['metadata'].get('manual'), link))
def checked_link(data, typed):
  link = stored_link(typed)
  require(valid_link(link), 'Use a link that starts with https://, or a PDF on this computer, such as C:\\folder\\file.pdf.')
  require(not link.startswith(OWN_PDF) or link in used_links(data), f'{typed.strip()} is not in this deck. Embed it first, under Decks, Sources and PDFs.')
  return link
def sources_text(data, q):
  """What backs up an answer, one per line, as you edit it."""
  main = manual_link(data['metadata'].get('manual')) or ''
  rows = [(*(split_page(place['url']) if place.get('url') else (main, f"{place['page']:g}")), place.get('text') or '') for place in places_of(q)]
  return '\n'.join(' | '.join([readable_link(link), page, text][:3 if text else 2 if page else 1]) for link, page, text in rows)
def read_sources(data, text):
  manual, pointers = data['metadata'].get('manual') or {}, []
  for line in filter(str.strip, text.split('\n')):
    typed, page, words = [' '.join(part.split()) for part in (line + '||').split('|', 2)]
    link, words = checked_link(data, typed), {'text': words} if (words := words.strip(' |')) else {}
    require(not page or re.fullmatch(r'\d+(\.\d+)?', page) and is_pdf(link), 'A page has to be a number, and only works for a PDF.')
    main = page and link in (manual_link(manual), manual.get('url'))
    pointers.append({**({'page': float(page) if '.' in page else int(page)} if main else {'url': link.split('#')[0] + f'#page={page}' if page else link}), **words})
  return pointers
def split_page(url): return match.groups() if (match := re.fullmatch(r'(.*\.pdf(?:\?[^#]*)?)#page=(\d+)', url, re.I)) else (url, '')
def used_links(data):
  """Every link that backs up an answer and how many questions use it. A page of the manual counts for the manual's link."""
  main = manual_link(data['metadata'].get('manual'))
  used = Counter({link: 0 for link in (main, *sources_of(data['metadata'])) if link and (link == main or link != data['metadata']['manual'].get('url'))})
  for q in data.questions: used.update({split_page(place['url'])[0] if place.get('url') else main for place in places_of(q)} - {None})
  return used
def is_pdf(url): return bool(re.search(r'\.pdf($|[?#])', url, re.I))
def set_source(data, link, path=None):
  """Embed a PDF for a link or under its own name, or remove it. Saved copies of the deck hold it too. Returns the link."""
  manual = data['metadata'].get('manual') or {}
  if path:
    require(path.is_file(), f'There is no file {path.name} there.')
    content = path.read_bytes()
    require(content.startswith(b'%PDF-'), 'That is not a PDF.')
    require(len(content) <= MAX_SOURCE, 'That file is too large. A deck can hold PDFs up to 100.0 MB.')
    source, name, number = {'id': source_id(content), 'name': path.name[:100], 'size': len(content)}, re.sub(r'[\\/:|\s]+', ' ', re.sub(r'\.pdf$', '', path.name, flags=re.I)).strip()[:90] or 'Source', 1
    while not link or number > 1 and (source_of(data, link) or source)['id'] != source['id']:
      link, number = stored_link(f"{name}{f' {number}' if number > 1 else ''}.pdf"), number + 1
    write_bytes(source_path(source), content)
  key = source_key(manual, link)
  files = {other: row for other, row in (manual.get('files') or {}).items() if other != key}
  data.change({}, manual={**manual, 'files': {**files, **({key: source} if path else {})}, 'edited': clock()})
  return link
def replace_link(data, old, typed):
  """Replace a link everywhere. Pages and highlights stay."""
  new, manual = stored_link(typed), data['metadata'].get('manual')
  source, key = source_of(data, old), source_key(manual, old)
  if not (source and new.startswith(OWN_PDF)): checked_link(data, typed)
  points = lambda place: place.get('url') and split_page(place['url'])[0] == old
  users, main = [q for q in data.questions if any(map(points, q['validation'].get('pointers', [])))], old == manual_link(manual)
  require(new.startswith('https://') or local_manual(new), 'There is no such file on this computer.')
  require(is_pdf(new) or not main and not any(points(place) and split_page(place['url'])[1] for q in users for place in q['validation']['pointers']), 'Questions point at pages of this link, so the new one has to be a PDF.')
  if new == old: return
  # A copy on this computer opens where it can. Other devices keep using the online one.
  if main: manual = {**({**manual, 'local': new} if local_manual(new) else {'url': new, **{key: manual[key] for key in ('page_offset', 'files') if key in manual}}), 'edited': clock()}
  if source and source_key(manual, new) != key: manual = {**manual, 'files': {**({new: source} if is_pdf(new) else {}), **{link: row for link, row in manual['files'].items() if link != key}}, 'edited': clock()}
  def moved(place):
    if not points(place): return place
    page, rest = split_page(place['url'])[1], {key: value for key, value in place.items() if key != 'url'}
    return {'page': int(page), **rest} if page and new == manual_link(manual) else {'url': new + (f'#page={page}' if page else ''), **rest}
  data.change({('question', q['id']): {**q, 'validation': {**q['validation'], 'pointers': [*map(moved, q['validation']['pointers'])]}} for q in users}, manual=manual if main or source else None)
def rename_source(data, old, new):
  """Rename a source, or take it from its questions if there is no new name. Hand-picked sets count too."""
  if old == new: return
  swap = lambda sources: [{**source, 'name': new} if source.get('name') == old else source for source in sources if new or source.get('name') != old]
  sets = data['metadata'].get('sets') or {}
  rest = {name: ids for name, ids in sets.items() if name != old}
  if old in sets and new: rest[new] = list(dict.fromkeys([*rest.get(new, []), *sets[old]]))
  data.change({('question', q['id']): {**q, 'sources': swap(q['sources'])} for q in data.questions if any(source.get('name') == old for source in q.get('sources', []))}, sets=rest if old in sets else None)
  for key in sets.get(old, []): PICKED[key].discard(old)
  before = load_filters(data)
  after = tuple(set(replace_tag(values, ('source', old), ('source', new) if new else None)) for values in before)
  if before != after: save_filters(data, *after)
def drop_link(data, link):
  """Take a link and its PDF out of the deck and its questions."""
  manual = data['metadata'].get('manual') or {}
  key, main = source_key(manual, link), link == manual_link(manual)
  points = lambda place: split_page(place['url'])[0] == link if place.get('url') else main
  users = [q for q in data.questions if any(map(points, places_of(q)))]
  changes = {('question', q['id']): {**q, 'validation': {**{name: value for name, value in q['validation'].items() if name != 'quote' or not main}, 'pointers': [{name: value for name, value in place.items() if name != 'ends'} for place in places_of(q) if not points(place)]}} for q in users}
  if main or key in (manual.get('files') or {}):
    manual = {name: value for name, value in manual.items() if not main or name not in ('url', 'local', 'page_offset')}
    manual = {**manual, 'files': {other: row for other, row in (manual.get('files') or {}).items() if other != key}, 'edited': max(clock(), (manual.get('edited') or 0) + 1)}
  else: manual = None
  data.change(changes, manual=manual)

def edit_links():
  data, picked, notice = Store(), 0, ''
  while True:
    names = Counter(name for q in data.questions for name in source_names(q))
    used = [*((('name', name), number) for name, number in sorted(names.items())), *used_links(data).most_common()]
    picked = min(picked, max(0, len(used) - 1))
    entry = used[picked][0] if used else ''
    named = isinstance(entry, tuple)  # Where questions came from. The others are links.
    link = '' if named else entry
    source = source_of(data, link)
    picker = choices([f"{url[1] if isinstance(url, tuple) else readable_link(url)}  {plural(number, 'question')}{', embedded' * bool(isinstance(url, str) and source_of(data, url))}" for url, number in used], picked) if used else Label('No links yet.')
    shown = entry[1] if named else readable_link(link)
    fields, about = {'name' if named else 'link': shown} if used else {}, 'An embedded PDF is part of the deck and opens without internet.' + (f" This link has one: {source['name']}." if source else '')
    embeds = [('Replace PDF' if source else 'Embed its PDF', 'embed'), *([('Remove PDF', 'remove', 'class:excluded')] if source else [])] if is_pdf(link) else []
    action = form('Sources and PDFs', fields, [*([('Rename' if named else 'Replace link', 'save', 'class:primary'), *embeds, ('Remove this source', 'drop', 'class:excluded')] if used else []), ('Embed a new PDF', 'new'), ('Close', None)], notice, [picker, Label(about), *([Label('Replacing a link replaces it in all questions. Pages and highlights stay.')] if used else [])])
    if used and (action is None or isinstance(action, int)) and not keeps_edits(shown, next(iter(fields.values())).text): continue
    if action is None: return
    notice = ''
    if isinstance(action, int): picked = action
    else:
      try:
        if action == 'drop':
          if confirm('Remove this source on all devices? Its questions stay.', 'Remove'): rename_source(data, entry[1], '') if named else drop_link(data, link)
        elif action == 'save' and named: rename_source(data, entry[1], fields['name'].text.strip() or entry[1])
        elif action == 'save': replace_link(data, link, fields['link'].text)
        elif action in ('embed', 'new') and (path := path_dialog('Embed a PDF', '')):
          new = set_source(data, link if action == 'embed' else '', path)
          notice = f'Embedded {path.name}.'
          if action == 'new': picked, notice = len(names) + [*dict(used_links(data).most_common())].index(new), f'Embedded. To show it beside a question, add {readable_link(new)} to the sidebar sources of that question.'
        elif action == 'remove' and confirm('Remove the PDF from this deck on all devices? ' + ('Questions that show it then have nothing to open.' if no_web(link) else 'Its links then open online.'), 'Remove'): set_source(data, link)
      except Exception as error: notice = str(error)

def demo_used():
  """Whether you have answered or changed anything in the demo. It comes with a few sample answers, all from its first days."""
  data = Store()
  return bool(edited(data['metadata'])) or any(event['at'] >= '2026-01-03' for row in data['tracking'].values() for event in (row.get('correct') or []) + (row.get('wrong') or []))

SYNC_METHODS = {'Off': ('off', 'Your progress stays on this computer.'), 'Device code': ('code', 'Your devices keep each other up to date. No account needed.'), 'Nostr account': ('nostr', 'The same, but each device signs in with one account.'), 'Linked file': ('link', 'Keeps all your decks and progress in a file you choose, such as one in a cloud folder.')}
def save_copy():
  path = path_dialog('Export', files_folder() / 'practice-copy.json')
  if path and path.is_dir(): path /= 'practice-copy.json'
  if path is None or path.exists() and not confirm(f'Replace {path.name}?', 'Replace'): return ''
  require(path not in deck_files(), 'That is one of your decks. Choose another name.')
  write_file(path, to_json(everything(sources=True)) + '\n')
  missing = sorted({source['name'] for source in all_sources() if not source_path(source).is_file()})
  return f'Saved everything to {path.name}.' + (f" Without {', '.join(missing)}, which isn’t on this device yet." if missing else '')
def load_copy():
  path = path_dialog('Import', files_folder())
  if path is None: return ''
  require(path.is_file(), f'There is no file {path.name} there.')
  how = view('Import', [Label(f'Add the progress in {path.name} to yours, or replace yours with it? Decks you don’t have yet are added either way.')], [('Add to mine', 'add', 'class:primary'), ('Replace mine', 'replace'), ('Cancel', None)])
  with HANDS: return load_file(path, how == 'replace' and sync_settings()['method'] in ('off', 'link')) if how else ''  # Otherwise the next sync would bring back whatever it replaced.
def times_of(progress, field):
  if field == 'exams': return [row['at'] for row in read_scores(progress.get('exams'))]
  if field == 'guess': return [event['at'] for row in progress['tracking'].values() for event in row.get('correct') or [] if event.get('guess')]
  return [event['at'] if isinstance(event, dict) else event for row in progress['tracking'].values() for event in ([row['viewed']] if field == 'viewed' and row.get('viewed') else row.get(field) or [])]

def busy_with(title, work):
  """Do something that takes a moment, and show how far it is."""
  return view(title, [Label(lambda: SYNCER.text() if SYNCER.busy else f'{SYNCER.step[0]}…  {bar(SYNCER.step[1], SYNCER.step[2])}  {SYNCER.step[1]} of {SYNCER.step[2]}' if SYNCER.step[2] > 8 else 'One moment…')], work=work)
def settings():
  """The Sync tab. Each choice counts at once. Returns the tab to show next, if any."""
  notice, code, account, relay = '', text_field(), text_field(password=True), text_field(sync_settings()['relay'])
  while True:
    now_, memory = sync_settings(), read_memory()
    method, on, others = now_['method'], SYNCER.on(), other_devices(memory)
    status = lambda: SYNCER.text() or (f"Linked to {now_['file']}." if method == 'link' and now_['file'] else {'code': 'Not syncing yet. Add a device here, or enter a code from one that syncs already.', 'nostr': 'Sign in to start syncing.'}.get(method, '') if not on else 'Changes sync by themselves.')
    body = [Label(next(text for value, text in SYNC_METHODS.values() if value == method), style='class:muted'), Label(status)]
    if method == 'link': body.append(row(('Choose another file' if now_['file'] else 'Choose a file', 'file', 'class:primary')))
    if method == 'nostr': body += [Label('Account key (nsec1…), which is not kept'), account, row(('Sign in again' if on else 'Sign in', 'sign'), *([] if on else [('New account', 'account')]))]
    if method == 'code' or on and method == 'nostr': body.append(row(('Add device', 'add', 'class:primary'), *([('Sync now', 'now')] if on else [])))
    if method == 'code' and not others: body += [Label('Code from another device, or a saved sync key'), code, row(('Join', 'join'))]
    if on and method in ('code', 'nostr'): body += [Label(''), Label(f'{device_name()}  (this device)'), *(row(Label(f"{device['name']}  {when_ago(device['at'])}", dont_extend_width=True), ('Remove', ('remove', identity))) for identity, device in others)]
    if method in ('code', 'nostr'): body += [Label(''), Label('Relays, with spaces between'), relay, *([row(('Show key', 'show'), ('New key', 'fresh', 'class:excluded'))] if on else [])]
    action = view('Settings', [*body, notice_line(notice)], [('Import', 'load'), ('Export', 'save'), ('Close', None)], header=[tab_row(('Study', 'Sync'), 'Sync'), row(Label('Sync method:', dont_extend_width=True), *((('✓ ' if value == method else '  ') + name, ('method', value), 'class:included' if value == method else '') for name, (value, _) in SYNC_METHODS.items()))], home=True)
    if action == 'refresh': continue
    notice, typed = '', relay.text.strip()
    try:
      if method in ('code', 'nostr') and typed != now_['relay']: save_sync(relay=' '.join(relay_urls(typed)))
      if action is None: return None
      if action == 'load': notice = load_copy()
      elif action == 'save': notice = save_copy()
      elif action == 'file':
        path = path_dialog('Choose a file', Path(now_['file']) if now_['file'] else files_folder() / 'practice-sync.json')
        if path:
          require(path not in deck_files(), 'That is one of your decks. Choose another name.')
          if not path.exists(): write_file(path, to_json(everything()) + '\n')
          with HANDS: fold_file(path)
          save_sync(file=str(path))
      elif action == 'add': notice = add_device()
      elif action == 'join':
        text = code.text
        notice = busy_with('Joining', lambda: join_device(text))
        code.text = ''
      elif action == 'now': notice = busy_with('Syncing', sync_now)
      elif action in ('sign', 'account'):
        secret = account.text
        if action == 'account':
          secret = key_text('nsec', new_key())
          message(f'{qr_text(secret)}\n\n{secret}\n\nSave this key in a password manager, then close this. You need it to sign in on your other devices, and nothing brings it back.', 'Your new account')
        notice = busy_with('Signing in', lambda: sign_in(secret))
        account.text = ''
      elif action == 'show':
        secret = key_text('sync', keyring_value('key')) + relay_after(now_['relay'])
        message(f'{qr_text(secret)}\n\n{secret}\n\nAny device can join with this, at any time. Keep it in a password manager: whoever has it can read what you sync.', 'Sync key')
      elif action == 'fresh':
        if confirm('Make a new sync key? A lost device can then no longer sync. Your other devices need a new code' + ('' if method == 'code' else ', or to sign in again') + ', and a saved sync key stops working.', 'New key'):
          secret = account.text
          notice = busy_with('New key', lambda: change_key(secret))
      elif action[0] == 'remove':
        device = memory['devices'][action[1]]
        if confirm(f"Remove {device['name']}? It stops syncing the next time it connects, and keeps what it has. If you lost it, make a new sync key instead.", 'Remove'):
          with SYNCING:
            memory = read_memory()
            memory['devices'][action[1]] = {'name': device['name'], 'at': clock(), 'out': True}
            keep_memory(memory)
          notice = busy_with('Syncing', sync_now)
      elif action[0] == 'method':
        save_sync(method=action[1])
        SYNCER.error = ''
      elif isinstance(action, tuple): return action[1]
    except Exception as error: notice = str(error)

def main():
  global BANK
  require(sys.stdin.isatty(), "Run this script in an interactive terminal.")
  if (last := files_folder() / str(read_ui().get('open'))).is_file(): BANK = last
  if not BANK.exists(): BANK = next(iter(deck_files()), BANK)
  notice = ''
  deck_files()  # Takes PDFs out of decks that hold them.
  try: data = Store()
  except (OSError, ValueError) as error: raise SystemExit(f'Cannot read {BANK.name}: {error}') from None
  for path in files_folder().glob("*.*.tmp"):  # Left by a crash while saving.
    with suppress(OSError):
      if time.time() - path.stat().st_mtime > 3600: path.unlink()
  SYNCER.start()
  with suppress(KeyboardInterrupt):
    while True:
      if is_demo(BANK) and not demo_used() and (real := [path for path, identity in deck_files().items() if identity]):  # A deck of your own takes the place of a demo that nobody used.
        BANK = max(real, key=lambda path: path.stat().st_size)
        save_ui(open=BANK.name)
      if data.version != version_of(BANK): data = Store()  # A sync may have changed it.
      if (action := home(data, notice)) is None: break
      if action == 'refresh': continue
      notice = ''
      try:
        if action in ('today', 'practice', 'exam', 'boss'):
          while test(data, action) == 'start': pass
        elif action == 'sync' and SYNCER.on(): notice = home(data, work=lambda: fold_file(Path(sync_settings()['file'])) and '' or 'Up to date with the linked file.' if sync_settings()['method'] == 'link' else sync_now())
        elif action in ('options', 'sync'): options(data, 'Study' if action == 'options' else 'Sync')
        elif action == 'history': history(data)
        elif action == 'ready': message(ready_text(data, read_study(data)), 'Readiness')
        elif action == 'decks':
          with HANDS: data = open_deck() or data  # Nothing changes under your hands.
        elif action == 'help': message(HELP, 'Help')
        elif action == 'fold': save_ui(filters_open=not filters_open())
        elif action[0] == 'reset':
          if not confirm('Make the questions in progress new again, on all devices? This erases their answers.' if action[1] == 'started' else f'Reset “{SHOWN.get(action[1], action[1])}” on all devices?', 'Reset'): continue
          if action[1] == 'started':
            for q in data.questions:
              if ('history', 'Started') in filters_for(q, data['tracking'], read_study(data)['readyDays']): data['tracking'][q['id']] = {'reset': [clock()] * 2}
          else: mark_reset(data, action[1])
          for identity, record in list(data['tracking'].items()):
            if action[1] == 'guess': record['correct'] = [event for event in record.get('correct', []) if not event.get('guess')]
            else: record.pop(action[1], None)
            if not record.get('correct', True): del record['correct']
            if action[1] == 'skipped' and unanswered(record): record.pop('viewed', None)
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
  if SYNCER.on(): print('Syncing…')
  SYNCER.finish()

if __name__ == "__main__": main()
