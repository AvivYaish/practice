#!/usr/bin/env python3
# Installation: Python 3.9+ and `python -m pip install "prompt_toolkit>=3.0.52,<4" "filelock>=3.13,<4"`
# Sync: `python -m pip install "nostr-sdk==0.45.1" "websockets>=12,<18" "keyring>=24,<26"`
# Pictures (optional): `python -m pip install pillow resvg-py`
# Usage: `python practice.py [--web]`

from collections import Counter, defaultdict
from contextlib import contextmanager, suppress
from datetime import datetime, timedelta, timezone
from functools import cached_property, lru_cache, partial
from copy import deepcopy
from uuid import uuid4
from urllib.parse import quote, unquote_to_bytes
from urllib.request import Request, urlopen
from itertools import count
from types import SimpleNamespace
import asyncio, base64, gzip, hmac, html, io, json, os, random, re, shutil, sys, time, webbrowser, zlib
from pathlib import Path

if __name__ == "__main__":
  from argparse import ArgumentParser
  parser = ArgumentParser(description="Practice questions in the terminal or browser.")
  parser.add_argument("--web", action="store_true", help="Open the webapp on localhost.")
  if parser.parse_args().web:
    from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
    host = "127.0.0.1:8765"
    url = f"http://{host}/index.html"
    folder, served = Path(__file__).resolve().parent, "/manual.pdf"
    manual = folder / "manual.pdf"
    with suppress(Exception):  # The deck names its manual, and can name a local copy in another folder.
      named = json.loads((folder / "db.json").read_text(encoding="utf-8-sig"))["metadata"]["manual"]
      name = named["url"].split("?")[0].rsplit("/", 1)[-1]
      if name.lower().endswith(".pdf"): manual, served = folder / name, "/" + name  # Never serve any other file.
      copy = Path(unquote_to_bytes(named["local"].removeprefix("file:///")).decode())
      if copy.suffix.lower() == ".pdf" and copy.is_file(): manual = copy
    class Handler(SimpleHTTPRequestHandler):
      def send_head(self):
        """Serve the web app and its manual and nothing else, and only to pages on this address."""
        if self.path.split("?")[0] in ("/", "/index.html", served) and self.headers.get("Host") == host: return super().send_head()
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
        return str(manual) if path.split("?")[0] == served else super().translate_path(path)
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
  from prompt_toolkit.widgets import Button, Frame, Label, RadioList, TextArea
except ImportError:
  raise SystemExit('Install once: python -m pip install "prompt_toolkit>=3.0.52,<4" "filelock>=3.13,<4"') from None

LOCAL_BANK = BANK = Path(__file__).with_name("db.json")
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
    with locked(path): return Store(read_json(path))
  except (json.JSONDecodeError, UnicodeDecodeError, TypeError, AttributeError): raise ValueError(f"{path.name} is not a deck file.") from None
  except ValueError as error: raise ValueError(f"{path.name}: {error}") from None
def to_json(data): return json.dumps(data, ensure_ascii=False, indent=2)
written = None, ""  # The questions last written and their text. They are nearly the whole file and rarely change.
def write_database(path, data):
  """Swap in the new database file in one step. The caller holds the lock."""
  global written
  if written[0] is not data["questions"]:
    packed = pack_pictures(data)
    written = data["questions"], to_json({key: packed[key] for key in ("pictures", "questions")})
  write_file(path, to_json({key: value for key, value in data.items() if key != "questions"})[:-2] + "," + written[1][1:] + "\n")
def write_file(path, text):
  """Replace a file in one step, so a crash never leaves half of it."""
  temporary = path.with_suffix(".tmp")
  with temporary.open("w", encoding="utf-8") as file:
    file.write(text)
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
def save_ui(**changes):
  with suppress(OSError): write_file(UI_STATE, json.dumps({**read_ui(), **changes}) + "\n")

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
    self.version = None  # Which version of the file this is.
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
  def deleted(self): return edited(self["metadata"]).keys() - {q["id"] for q in self.questions}
  @property
  def records(self):
    metadata = self["metadata"]
    versions = metadata.get("sync_edits", {})
    values = (("question", {q["id"]: q for q in self.questions}, versions.get("questions", {})), ("tag", metadata.get("tag_definitions", {}), versions.get("tags", {})))
    return {(kind, key): {"value": rows.get(key), **stamps.get(key, {})} for kind, rows, stamps in values for key in rows | stamps}

  def change(self, changes=None, imported=False, progress=False, renamed=None, manual=None):
    # True means progress changed here. A dict is progress that was downloaded.
    with locked():
      current = self if self.version == version_of(BANK) else Store(read_json(BANK), self)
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
      write_database(BANK, updated)
      self.clear()
      self.update(updated)
      self.revision, self.version = updated.revision, version_of(BANK)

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

def read_resets(value):
  return {field: list(row) for field, row in (value if isinstance(value, dict) else {}).items()
    if field in ("wrong", "correct", "skipped", "viewed", "exams") and list_of(row, lambda at: type(at) is int and at >= 0) and len(row) == 2}

def mark_reset(data, field): data["resets"] = {**read_resets(data.get("resets")), field: [clock()] * 2}

def read_scores(value):
  """Keep the mock exam scores that are valid, oldest first."""
  numbers = (("total", 1, 500), ("right", 0, 500), ("pass", 1, 100), ("seconds", 0, 9007199254740991))
  rows = [row for row in (value if isinstance(value, list) else []) if isinstance(row, dict) and valid_time(row.get("at"))
    and all(type(row.get(key)) is int and low <= row[key] <= high for key, low, high in numbers) and row["right"] <= row["total"]]
  return [row for _, row in sorted({row["at"]: row for row in rows}.items())]

def progress_of(data):
  included, excluded = load_filters(data)
  return {"updated": data["progress_updated"], "tracking": data["tracking"], "filters": {"included": sorted(map(list, included)), "excluded": sorted(map(list, excluded))}, **{key: data[key] for key in SETTINGS if data.get(key)}}

def unanswered(row): return not row.get("wrong") and not row.get("correct")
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
    if 'skipped' in resets and unanswered(row) and valid_time(row.get('viewed')) and read_time(row['viewed']) <= resets['skipped'][1]:
      later = [at for at in (a.get('viewed'), b.get('viewed')) if valid_time(at) and read_time(at) > resets['skipped'][1]]
      if later: row['viewed'] = min(later)
      else: del row['viewed']
    if row: tracking[key] = row
  def pick(a, b): return own if a > b or a == b and own["updated"] > remote["updated"] else remote
  filters = pick(own.get("filters_updated") or 0, remote.get("filters_updated") or 0)
  a, b = own.get("study"), remote.get("study")
  a, b = (study if isinstance(study, dict) else None for study in (a, b))
  study = a if not b else b if not a else pick(a.get("updated") or 0, b.get("updated") or 0)["study"]
  merged = {"tracking": tracking, "filters": filters["filters"], "filters_updated": filters.get("filters_updated") or 0, "resets": resets,
    "exams": [row for row in read_scores(read_scores(remote.get("exams")) + read_scores(own.get("exams"))) if kept("exams", row["at"])]}
  return {**merged, "study": study} if study else merged

def repair_progress(row, own):
  """Another version of the app may have uploaded something we can't fully read. Keep every answer that is readable."""
  require(isinstance(row, dict) and isinstance(row.get("tracking"), dict), "The progress on the relay can't be read. Sync from the web app to replace it.")
  tracking = {key: {"viewed": track["viewed"] if isinstance(track.get("viewed"), str) else None, **{field: list(filter(valid, track[field])) if isinstance(track.get(field), list) else [] for field, valid in EVENTS.items()}} for key, track in row["tracking"].items() if isinstance(track, dict)}
  return {**row, "tracking": tracking, "updated": row["updated"] if type(row.get("updated")) is int and row["updated"] >= 0 else 0, **({} if valid_filters(row.get("filters")) else {"filters": own["filters"], "filters_updated": 0})}

def progress_key(progress):
  filters = {key: sorted(map(list, progress["filters"][key])) for key in ("included", "excluded")}
  plain = {"updated": 0, **progress, "resets": {}}  # Merging with nothing sorts the answers and drops repeats, same as the web app.
  return [merge_progress(plain, {**plain, "tracking": {}})["tracking"], filters, progress.get("filters_updated") or 0, progress.get("study") or None, read_resets(progress.get("resets")), read_scores(progress.get("exams"))]

def sync_decks(data, newest, decode, pieces, post):
  """Share the deck list both ways. Decks we don't have become files, and this deck's questions upload once, in parts."""
  read = lambda address: decode(event) if (event := newest(address)) else None
  listed, files, mine, notes = (read("practice-decks") or {}).get("decks"), deck_files(), known_decks(), []
  listed = {identity: deck for identity, deck in (listed if isinstance(listed, dict) else {}).items() if isinstance(deck, dict) and type(deck.get("updated")) is int}
  # The newest change to each deck wins, so a deleted deck stays deleted.
  changed = {identity: deck for identity, deck in mine.items() if deck["updated"] > listed.get(identity, {}).get("updated", 0) and (identity in listed or not identity)}
  for identity, deck in listed.items():
    if identity in changed or deck.get("deleted") or identity and not hex32(identity): continue
    name, path = deck_name(deck.get("name")), next((path for path, known in files.items() if known == identity), None)
    if path:
      if deck["updated"] <= mine.get(identity, {}).get("updated", 0): continue
      if name and name != deck_title(path):
        notes.append(f"Renamed {deck_title(path)} to {name}")
        with suppress(ValueError): move_deck(path, name)
    elif identity:
      manifest = read(bank := f"practice-bank-{identity}") or {"metadata": {}, "parts": 0}
      require(isinstance(manifest.get("metadata"), dict) and type(manifest.get("parts")) is int and 0 <= manifest["parts"] <= 2000, "Invalid deck questions.")
      parts = pieces(bank + "-", manifest["parts"])
      require(all(part.get("base") == manifest.get("base") and isinstance(part.get("questions"), list) for part in parts), "Deck questions are incomplete. Sync the other device again.")
      title = name or identity
      path = next(path for n in count(1) if not (path := files_folder() / f"{title}{f' {n}' if n > 1 else ''}.json").exists())
      base = {"base": manifest["base"]} if hex32(manifest.get("base")) else {}
      write_database(path, Store({"metadata": {"title": title, **manifest["metadata"], "deck": identity, **base}, "questions": [q for part in parts for q in part["questions"]]}))
      notes.append("Added " + path.stem)
    mine[identity] = {"name": name, "updated": deck["updated"]}
    save_ui(decks=mine)
  own = {identity: {"name": path.stem, "updated": clock()} for path, identity in files.items() if identity and identity not in listed}
  if own or changed:
    post("practice-decks", {"decks": {**listed, **own, **changed}}, newest("practice-decks"))
    notes += ["Shared " + deck["name"] for deck in own.values()] + [f"{'Deleted' if deck.get('deleted') else 'Shared'} {deck['name'] or 'Practice Test'}" for deck in changed.values()]
  metadata = {key: value for key, value in data["metadata"].items() if key != "sync_edits"}
  stamped = edited(data["metadata"])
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
  from websockets.exceptions import WebSocketException
  from websockets.sync.client import connect
  url, secret = (keyring.get_password("practice", key) for key in ("relay", "nostr"))
  require(url and secret, "Open Settings and save a relay and Nostr account first.")
  url = os.environ.get("NOSTR_RELAY") or url
  require(url.startswith("wss://"), "Use a wss:// NOSTR_RELAY.")
  try: socket = connect(url, open_timeout=8, close_timeout=2, max_size=4 * 1024 * 1024)
  except (OSError, WebSocketException): raise ValueError("Cannot connect to relay.") from None
  with socket: yield url, Keys.parse(secret), socket

class Relay:
  """A relay connection used by one owner: your account or the app's own key.
  The account only stores that key, encrypted. Everything else belongs to the key, under labels that only your devices can work out."""
  KEY = "c7a6ebc3a6d2385cc4ce558be97ef7ba"  # Where the account keeps the key.

  def __init__(self, url, keys, socket, uploads=None, own=False):
    self.url, self.keys, self.socket, self.uploads, self.counts = url, keys, socket, [] if uploads is None else uploads, Counter()
    self.public_key = keys.public_key()
    self.pubkey, secret = self.public_key.to_hex(), bytes.fromhex(keys.secret_key().to_hex())
    self.label = (lambda name: hmac.new(secret, name.encode(), "sha256").hexdigest()) if own else str

  @cached_property
  def limit(self):
    limit = None
    with suppress(OSError, ValueError, AttributeError), urlopen(Request("https://" + self.url[6:], headers={"Accept": "application/nostr+json"}), timeout=8) as response:
      limit = json.load(response).get("limitation", {}).get("max_limit")
    require(type(limit) is int and limit >= 2, "Relay does not advertise a safe query limit in NIP-11.")
    return min(500, limit)

  def talk(self, message, finish, tag=None):
    from nostr_sdk import Event
    identity = message[1]["id"] if finish == "OK" else message[1]
    self.socket.send(json.dumps(message))
    while True:
      packet, text = None, self.socket.recv(timeout=8)
      with suppress(ValueError): packet = json.loads(text)
      require(isinstance(packet, list), "The relay sent something unreadable.")
      if packet[1:2] != [identity]: continue
      if packet[0] == "CLOSED" and finish == "EOSE": raise ValueError(packet[2] or "Relay closed subscription.")
      if packet[0] == finish:
        if finish == "OK" and not packet[2]: raise ValueError(packet[3] or "Relay rejected event.")
        if finish == "EOSE": self.socket.send(json.dumps(["CLOSE", identity]))
        return
      if packet[0] == "EVENT" and finish == "EOSE":
        event = packet[2]
        require(Event.from_json(json.dumps(event)).verify() and event["pubkey"] == self.pubkey and event["kind"] == 30078 and tag in event["tags"], "Invalid relay event.")
        yield event

  def exchange(self, message, finish, tag=None):
    from websockets.exceptions import ConnectionClosed
    try: return list(self.talk(message, finish, tag))
    except ConnectionClosed: raise ValueError("Relay disconnected.") from None
    except TimeoutError: raise ValueError("Relay timed out.") from None
    except ValueError: raise
    except Exception: raise ValueError("The relay sent something unreadable.") from None

  def query(self, tag, **bounds):
    return self.exchange(["REQ", uuid4().hex, {"authors": [self.pubkey], "kinds": [30078], "#" + tag[0]: [tag[1]], **bounds}], "EOSE", tag)

  def newest(self, name): return min(self.query(["d", self.label(name)], limit=1), key=self.newest_first, default=None)
  def decode(self, event): return unpack(self.keys.nip44_decrypt(self.public_key, event["content"]))
  def pieces(self, name, total): return [self.decode(event) if (event := self.newest(name + str(i))) else {} for i in range(total)]
  @staticmethod
  def newest_first(event): return -event["created_at"], event["id"]
  @staticmethod
  def address(event): return next((tag[1] for tag in event["tags"] if tag[0] == "d" and len(tag) > 1), "")

  def everything(self, tag):
    """Return the newest event at each address. A relay sends only so many at once, so ask for older ones until it has no more."""
    events, bounds = {}, {}
    while page := self.query(tag, limit=self.limit, **bounds):
      events.update((event["id"], event) for event in page)
      if len(page) < self.limit: break
      oldest = min(event["created_at"] for event in page)
      require(oldest < bounds.get("until", float("inf")), "Too many edits in one second to read safely from the relay.")
      bounds["until"] = oldest
    self.counts = Counter(event["created_at"] for event in events.values())
    return {self.address(event): event for event in sorted(events.values(), key=self.newest_first, reverse=True)}

  def sign(self, name, row, prior=None, group=None):
    from nostr_sdk import EventBuilder, Kind, Tag, Timestamp
    text, what = pack(row), "edit" if group else "progress"
    require(len(text) <= 65535, ("An edit" if group else "Progress") + " is too large for a Nostr event.")
    created = max(int(time.time()), prior["created_at"] + 1 if prior else 0)
    require(created - time.time() <= 2, f"Relay {what} has a future timestamp. Check device clocks.")
    while group and self.counts[created] >= min(400, self.limit - 1): created += 1
    time.sleep(max(0, created - time.time()))
    self.counts[created] += 1
    if prior: self.counts[prior["created_at"]] -= 1
    tags = [["d", self.label(name)]] + ([["t", group]] if group else [])
    return json.loads(EventBuilder(Kind(30078), self.keys.nip44_encrypt(self.public_key, text)).tags(list(map(Tag.parse, tags))).custom_created_at(Timestamp.from_secs(created)).finalize(self.keys).as_json())

  def upload(self, event):
    self.uploads.append(event["id"])
    try: self.exchange(["EVENT", event], "OK")
    except ValueError as error:
      if not re.match("replaced|duplicate", str(error)): raise  # A newer one is there. The next round reads it.
  def post(self, name, row, prior=None, group=None): self.upload(self.sign(name, row, prior, group))

  def own(self):
    """Open the app's own key. The first sync makes one."""
    from nostr_sdk import Keys
    if not (entry := self.newest(self.KEY)):
      created = self.sign(self.KEY, {"key": Keys.generate().secret_key().to_hex()})
      if not (entry := self.newest(self.KEY)): self.upload(entry := created)  # Another device may have been faster.
    row = self.decode(entry)
    require(isinstance(row, dict) and isinstance(row.get("key"), str) and re.fullmatch("[0-9a-f]{64}", row["key"]), "Invalid sync key.")
    return Relay(self.url, Keys.parse(row["key"]), self.socket, self.uploads, True)

def pack(row): return base64.b64encode(gzip.compress(json.dumps(row, ensure_ascii=False, separators=(",", ":")).encode())).decode()
def unpack(text): return json.loads(gzip.decompress(base64.b64decode(text, validate=True)))

def sync_all(data):
  """Swap edits, progress and decks. After an upload, look again: if another device synced at the same moment, one replaced the other, so combine them and send that."""
  notes = []
  with relay() as link:
    account = Relay(*link)
    for attempt in range(10):
      if attempt: time.sleep(1 + random.random() / 2)
      account.uploads.clear()
      owner = account.own()
      for kind in ({"editing": True}, {}, {"decks": True}):
        note = sync(data, owner, **kind)
        if note not in ("", "Up to date", *notes): notes.append(note)
      if not account.uploads: return ". ".join(notes or ["Up to date"]) + "."
  raise ValueError("Other devices keep syncing. Try again.")

def sync(data, link, editing=False, decks=False):
  """Swap edits, progress or decks with the relay once."""
  if decks: return sync_decks(data, link.newest, link.decode, link.pieces, link.post)
  if not editing: data.change()
  deck = data["metadata"].get("deck")
  name = ("practice-edit" if editing else "practice-progress") + (f"-{deck}" if hex32(deck) else "")
  label, published = link.label(name), 0
  address_of = lambda row: link.label(f"{name}:{row['address']}") if editing else label
  if editing: events = link.everything(["t", label])
  else: events = {label: event} if (event := link.newest(name)) else {}
  latest, remote, damaged = {}, {}, False
  for address, event in events.items():
    row = link.decode(event)
    if not editing and isinstance(row, dict) and type(row.get("parts")) is int:
      # Big progress comes in parts, and each part says which upload it belongs to.
      parts = link.pieces(name + ":", row["parts"]) if 1 <= row["parts"] <= 1000 else [{}]
      if not all(part.get("id") == row.get("id") and isinstance(part.get("data"), str) for part in parts):
        # This upload stopped halfway. Every device still has its own answers, so ours can replace it.
        latest[address] = event, {}
        continue
      row = unpack("".join(part["data"] for part in parts))
    try: validate_snapshot(row, editing)
    except (ValueError, AttributeError):
      if editing: raise
      row, damaged = repair_progress(row, progress_of(data)), True
    require(address == address_of(row), "Invalid edit address.")
    key = (row["type"], row["key"]) if editing else ("progress", "")
    latest[address] = event, row
    remote[key] = max(remote.get(key, row), row, key=rank)
  if editing:
    records = data.records
    data.change({key: row for key, row in remote.items() if rank(row) > rank(records.get(key, {}))}, imported=True)
    local = ({"type": kind, "key": key, **row} for (kind, key), row in data.records.items() if "updated" in row and rank(row) > rank(latest.get(address_of(row), (None, {}))[1]))
  else:
    own = progress_of(data)
    received = False
    if progress := remote.get(("progress", "")):
      merged = merge_progress(own, progress)
      for key in data.deleted: merged["tracking"].pop(key, None)
      send, received = damaged or progress_key(merged) != progress_key(progress), progress_key(merged) != progress_key(own)
      merged["updated"] = max(clock(), own["updated"], progress["updated"] + 1) if send else max(own["updated"], progress["updated"])
      data.change(progress=merged)
      require(data["progress_updated"] == merged["updated"], "Progress changed during sync. Sync again.")
      if not send: return "Received" if received else "Up to date"
      own = merged
    local = [own]
  for published, row in enumerate(local, 1):
    prior = latest.get(address_of(row), (None, None))[0]
    if editing:
      link.post(f"{name}:{row['address']}", row, prior, label)
      continue
    text, signed = pack(row), []
    if len(text) > 60000:
      identity, chunks = uuid4().hex, [text[i:i + 48000] for i in range(0, len(text), 48000)]
      signed = [link.sign(f"{name}:{i}", {"id": identity, "data": chunk}, link.newest(f"{name}:{i}")) for i, chunk in enumerate(chunks)]
      row = {"updated": row["updated"], "id": identity, "parts": len(chunks)}
    signed.append(link.sign(name, row, prior))
    # If another device was faster, its answers have to be added first. The next round does that.
    if (link.newest(name) or {}).get("id") != (prior or {}).get("id"): link.uploads.append(None)
    else: [link.upload(event) for event in signed]
  return (f"Sent {plural(published, 'edit')}" if published else "") if editing else "Combined" if received else "Sent"

STYLE = Style.from_dict({'frame.border': '#767676', 'frame.label': 'bold', 'btn': 'bg:#39424f #ffffff', 'primary': 'bg:#0a4fc4 #ffffff bold', 'focus': 'bg:#ffcd00 #000000 bold', 'included': 'bg:#0b6b31 #ffffff', 'excluded': 'bg:#ab1d15 #ffffff', 'radio-selected': 'bg:#ffcd00 #000000 bold', 'muted': '#767676', 'field': 'bg:#dfe6f2 #000000'})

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

def button(text, value, style='', enabled=True):
  widget = Button(text, handler=partial(submit, value) if enabled else None, width=max(5, len(text) + 2))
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

def confirm(text, yes): return view('Are you sure?', [Label(text)], [(yes, True), ('Cancel', None)])
def notice_line(text): return Label(text, style='class:excluded' if text else '')
def keeps_edits(before, after): return before == after or confirm('Leave without saving?', 'Leave')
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

def text_field(text='', height=1, **options): return TextArea('' if text is None else str(text), height=height, multiline=height != 1, style='class:field', **options)
def text_area(text):
  return TextArea(text=str(text), read_only=True, scrollbar=True, wrap_lines=True, height=min(max(5, shutil.get_terminal_size().lines - 5), str(text).count('\n') + 3))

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
  questions = {'boss': lambda: boss_round(data, study), 'exam': lambda: study_pool(data)}.get(mode, lambda: pool(data.questions, *load_filters(data), data['tracking']))()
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

def manual_link(manual): return manual and (manual['local'] if local_manual(manual.get('local')) else manual.get('url'))
def places_of(q): return checks['pointers'] if 'pointers' in (checks := q.get('validation', {})) else [{'page': page} for page in checks.get('pages', [])]
def manual_pages(data, q):
  """(page, link) for each place that backs up the answer: a page of the manual, or the address set in the editor."""
  manual, places = data['metadata'].get('manual'), places_of(q)
  pages, links = dict.fromkeys(place['page'] for place in places if 'url' not in place), [(place['url'].split('/')[2] or place['url'].split('#')[0].rsplit('/', 1)[-1], place['url']) for place in places if 'url' in place and (place['url'].startswith('https://') or local_manual(place['url'].split('#')[0]))]
  if not isinstance(manual, dict) or not str(manual.get('url')).startswith('https://'): return links
  offset = manual['page_offset'] if type(manual.get('page_offset')) in (int, float) else 0
  url = manual_link(manual)
  return [(f'{page:g}', f'{url}#page={page + offset:g}') for page in pages] + links

def explanation(data, q):
  """The note, the manual quote and the links that back up an answer, one per line."""
  checks = q.get('validation', {})
  quote = [f"“{checks['quote']['text']}” (manual page {checks['quote']['page']:g})"] if checks.get('quote') else []
  links = [f"{'Manual page ' * page[0].isdigit()}{page}: {url}" for page, url in manual_pages(data, q)] + [str(ref.get('url')) for ref in checks.get('references', []) if str(ref.get('url')).startswith('https://')]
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
  if pages := manual_pages(s.data, q): lines.append(Label('Manual: page ' + ', '.join(page for page, _ in pages) + '  (6 or m opens it)', style='class:muted'))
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
  if answered: options = Label([part for at, i in enumerate(order) for part in ((marks(i)[0], f' {marks(i)[1]} {at + 1}. {texts[i]} '), ('', '\n'))][:-1])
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
  """Options has a Study tab and a Sync tab, like the web app. Return the open database, which changes when you link a file."""
  while tab:
    if tab == 'Study': tab = options_form(data)
    else: data, tab = settings(data)
  return data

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
def options_form(data, rules=RULES, title='Options'):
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
def deck_name(text): return '' if (name := re.sub(r'[^\w .-]', '', str(text or ''))[:80].strip(' .')).split('.')[0].upper() in RESERVED_NAMES else name
def deck_files():
  """Each deck is a database file next to this script. Return each file's deck ID, which is '' for the built-in deck."""
  found = {}
  for path in sorted(files_folder().glob('*.json')):
    try: found[path] = identity if hex32(identity := read_json(path)['metadata'].get('deck')) else '' if path.name == 'db.json' else None
    except PermissionError: raise  # Without this deck, a sync would add it again.
    except Exception: pass  # This isn't a deck.
  return found
def known_decks(): return read_ui().get('decks') or {}  # The last change to each deck's name, made here or received.
def note_deck(identity, name, **state):
  """Remember a change to a deck, so the next sync makes it everywhere."""
  known = known_decks()
  if identity is not None: save_ui(decks={**known, identity: {'name': name, 'updated': max(clock(), known.get(identity, {}).get('updated', 0) + 1), **state}})
def deck_title(path=None): return path.stem if (path := path or BANK).name != 'db.json' else known_decks().get('', {}).get('name') or 'Practice Test'

def move_deck(path, name):
  """Give a deck's file another name. The built-in deck stays db.json and only shows the new name."""
  global BANK, LOCAL_BANK
  if path.name == 'db.json': return
  target = path.with_name(name + '.json')
  require(not target.exists() or target.samefile(path), 'Another deck has this name.')
  patiently(Path.replace, path, target)
  BANK, LOCAL_BANK = (target if bank.resolve() == path.resolve() else bank for bank in (BANK, LOCAL_BANK))

def delete_deck(path):
  require(path.resolve() != BANK.resolve(), 'Open another deck first, then delete this one.')
  title, identity = deck_title(path), deck_files().get(path)
  if not confirm(f"Delete “{title}” and its progress{'' if identity is None else ' on all devices'}?", 'Delete'): return
  note_deck(identity, title, deleted=True)
  patiently(Path.unlink, path)

def restore_deck(path):
  """Write the built-in deck again. The web app beside this file holds it."""
  packed = re.search(r'<script id="data" type="text/plain">(.*?)</script>', path.with_name('index.html').read_text(encoding='utf-8'), re.S)
  require(packed, 'This index.html does not hold the deck.')
  write_database(path, Store(json.loads(zlib.decompress(base64.b64decode(packed[1]), -15))))
  note_deck('', '')

def open_deck():
  global BANK, LOCAL_BANK
  folder, known = files_folder(), deck_files()
  files, builtin = list(known), folder / 'db.json'
  field = text_field()
  picker = choices([deck_title(path) + (' (open)' if path.resolve() == BANK.resolve() else '') for path in files])
  picked = lambda text, action, style='': button(text, lambda: (action, picker.current_value), style)
  action = view('Decks', [Label('Decks are .json files in this folder. Sync shares them with your other devices.'), Label(''), picker, Label(''), Label('Name for a new or renamed deck'), field],
    [('Questions', 'edit'), ('Tags', 'tags'), ('Links', 'links'), ('Mock exam', 'exam'), ('New', 'new', 'class:primary'), picked('Rename', 'rename'), picked('Delete', 'delete', 'class:excluded'), *([('Restore Practice Test', 'restore')] if not builtin.exists() and (folder / 'index.html').exists() else []), ('Close', None)], focus=picker)
  if action is None: return None
  if action in ('edit', 'tags', 'links', 'exam'):
    if action == 'exam': options_form(Store(), EXAM_RULES, 'Mock exam')
    elif action == 'links': edit_links()
    else: edit_bank(action == 'tags')
    return Store()
  if action == 'restore': return restore_deck(builtin)
  if isinstance(action, tuple):
    action, path = action[0], files[action[1]]
    if action == 'delete': return delete_deck(path)
  name = deck_name(field.text)
  if action in ('new', 'rename'): require(name, 'Enter a new deck name.')
  if action == 'rename':
    move_deck(path, name)
    note_deck(known[path], name)
    return Store()
  if action == 'new':
    path = folder / (name + '.json')
    require(not path.exists(), 'Another deck has this name.')
    write_database(path, {'metadata': {'title': name, 'deck': uuid4().hex}, 'questions': [], **deepcopy(DEFAULT_PROGRESS)})
  else: path = files[action]
  loaded = read_deck(path)
  BANK = LOCAL_BANK = path
  return loaded

SHOWN = {'Unviewed': 'New', 'Correct': 'Right', 'correct': 'right'}  # Shorter names on screen. Saved filters keep the long ones.

def is_skipped(q, row):
  """Seen or skipped but never answered, so an answer takes the question out. Resetting "skipped" makes those questions new again."""
  return unanswered(row) and bool(row.get('skipped') or row.get('viewed') and q['answer'] is not None)
def source_names(q): return {source['name'] for source in q.get('sources', []) if source.get('name')} | PICKED.get(q['id'], set())
def filters_for(q, tracking):
  row = tracking.get(q['id'], {})
  guess = {('history', 'Guess')} if any(event.get('guess') for event in row.get('correct', [])) else set()
  if is_skipped(q, row): guess.add(('history', 'Skipped'))
  return guess | {('history', title) for title, field, present in HISTORY if field != 'skipped' and bool(row.get(field)) == present} | {('tag', t) for t in q.get('tags', [])} | {('source', name) for name in source_names(q)}

UNIQUE = ('tag', 'Unique')
TAG_ORDER = ('Unique', 'Overlapping', 'AI', 'Unreliable')  # These come first, or those the deck names under `tag_order`. The others follow by name.
def unique_only(questions, tracking):
  """Keep one question from each overlapping group: the one started first, or else the first in the deck."""
  best, began = {}, lambda q: (attempts(tracking.get(q['id'])) or [(float('inf'),)])[0][0]
  for q in questions:
    group = q.get('overlap')
    if group and (group not in best or began(q) < began(best[group])): best[group] = q
  return [q for q in questions if not q.get('overlap') or best[q['overlap']] is q]

def pool(bank, included=(), excluded=EXCLUDED, tracking=None):
  included, excluded, tracking = set(included), set(excluded) - {UNIQUE}, tracking or {}
  if UNIQUE in included: return unique_only(pool(bank, included - {UNIQUE}, excluded, tracking), tracking)
  groups = [group for kind in ('history', 'tag', 'source') if (group := {pair for pair in included if pair[0] == kind})]
  return [q for q in bank if not (excluded & (filters := filters_for(q, tracking))) and all(filters & group for group in groups)]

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

HELP = """Deck: the open deck. Decks lists them, makes and renames them, edits questions, tags and links, and sets the mock exam's rules.
Today's session: start here each day. Reviews come first, then new questions.
Practice all, Mock exam, Boss round: practice everything, sit a mock exam, or replay misses. A question you skipped is a mini boss: one right answer beats it.
Streak and Ready: your streak and how ready you are.
History, Options, Sync: past answers and scores, settings, and syncing the way you chose in Options.
Filters: choose one to include it, again to exclude, again to clear. Unique keeps one question from each overlapping group. The Filters button hides or shows them.
Clear selection clears your included filters. Reset erases one kind of record on every device.
In a quiz: the numbers answer, Enter moves on, 5 marks a guess, 6 opens the manual and then its next page, 8 shows the note, o lists overlapping questions, 9 reveals the answer, 0 ends.
Move with Tab or the arrow keys. Esc goes back."""

def home(data, notice='', work=None):
  study, tracking = read_study(data), data['tracking']
  included, excluded = load_filters(data)
  chosen, everywhere = in_sources(data.questions, included, excluded), Counter(tag for q in data.questions for tag in filters_for(q, tracking))
  counts = Counter(tag for q in chosen for tag in filters_for(q, tracking) if tag[0] != 'source') + Counter({tag: number for tag, number in everywhere.items() if tag[0] == 'source'})
  viewed = Counter(('source', name) for q in data.questions if tracking.get(q['id'], {}).get('viewed') for name in source_names(q))
  repeats = any(q.get('overlap') for q in data.questions)
  if repeats: counts[UNIQUE] = len(unique_only(chosen, tracking))
  order = data['metadata'].get('tag_order')
  if not list_of(order, lambda tag: isinstance(tag, str)): order = TAG_ORDER
  groups = [('Progress', [('history', title) for title in ('Unviewed', 'Skipped', 'Correct', 'Guess', 'Wrong')]), ('Tags', [('tag', tag) for tag in sorted({*tag_names(data), *(['Unique'] if repeats else [])}, key=lambda tag: (order.index(tag) if tag in order else len(order), tag))]), ('Sources', sorted(tag for tag in counts if tag[0] == 'source'))]
  count, questions = len(pool(data.questions, included, excluded, tracking)), study_pool(data)
  due, _, fresh, more = today_plan(data, study, questions)
  bosses, minis, extra = boss_plan(data, study, questions)
  ready = sum(readiness(study, tracking.get(q['id'])) for q in questions if q['id'] in tracking)
  control = lambda text, value, style='', enabled=True: button(text, value, style, enabled and not work)
  sync_control = Label(lambda: 'Syncing ' + '|/-\\'[int(time.monotonic() * 6) % 4]) if work else control('Sync'.center(12), 'sync')
  if work: sync_control.window.content.focusable = Condition(lambda: True)
  reviews = min(len(due), study['maxReviews'])
  days = round((exam_time(study['exam']) - add_days(clock(), 0)) / DAY) if study['exam'] else -1
  first = control("Today's session (Enter): " + ', '.join(filter(None, [reviews and (f'{reviews} of ' if reviews < len(due) else '') + plural(len(due), 'review'), fresh and f'{fresh} new'])) if reviews or fresh else f'Done today. {len(more)} more? (Enter)' if more else 'No questions match', 'today', 'class:primary', bool(reviews or fresh or more))
  columns = shutil.get_terminal_size().columns - 5
  line = lambda: Label('─' * columns, style='class:muted')
  body = [Label(notice, style='bold')] if notice else []
  body += [row(Label('Deck: ' + deck_title(), style='bold', dont_extend_width=True), control('Decks', 'decks'), control('Help', 'help')), first,
    row(control(f'Practice all: {count}', 'practice', enabled=bool(count)), control(f"{'Tailored' if study['mock']['tailor'] else 'Mock'} exam: {min(len(one_per_group(questions)), study['mock']['count'])}", 'exam', enabled=bool(questions)),
      control('Boss round: ' + ', '.join(f'{len(rows)} {word}' for rows, word in ((bosses, 'ready'), (minis, 'mini')) if rows) if bosses or minis else f'Boss round: done today. {min(len(extra), study["boss"]["size"])} more?' if extra else 'Boss round: none yet', 'boss', enabled=bool(bosses or minis or extra))),
    line(), Label(streak_text(data, study) + (f". Exam in {plural(days, 'day')}" if days > 0 else '. Exam today' if days == 0 else '')),
    row(control(f"{int(100 * ready / len(questions) + 1e-9)}% ready  {bar(ready, len(questions))}  {round(ready, 1):g} of {plural(len(questions), 'question')}" if questions else 'Readiness: no questions', 'ready', enabled=bool(questions))),
    line(), row(control('History'.center(12), 'history'), control('Options'.center(12), 'options'), sync_control),
    line()]
  # The filters fold away, and this device remembers how they were left. They start open.
  unfolded = filters_open()
  body.append(row(control(f"{'▾' if unfolded else '▸'} Filters", 'fold'), *([Label([('', 'Once to '), ('class:included', ' ✓ include '), ('', ', twice to '), ('class:excluded', ' ✗ exclude ')], dont_extend_width=True)] if unfolded else [])))
  if unfolded: body.append(
    row(control('Clear selection', ('filter', None), enabled=bool(included)), *(control('Reset ' + SHOWN.get(field, field), ('reset', field), 'class:excluded', everywhere['history', title] != (len(data.questions) if field == 'viewed' else 0)) for title, field, _ in HISTORY)))
  # Every filter gets the same width so names and counts line up in columns.
  for title, tags in groups if unfolded else []:
    across = 5 if title == 'Progress' and columns >= 100 else max(1, columns // 36)  # Progress fits on one line.
    width = columns // across - (17 if title == 'Sources' else 12)
    if tags: body += [Label(''), Label(f" {title}{' (% viewed)' if title == 'Sources' else ''} ".center(columns, '─'), style='class:muted')]
    for start in range(0, len(tags), across):
      body.append(row(*(control(f"{'✓' if tag in included else '✗' if tag in excluded else ' '} {name if len(name) <= width else name[:width - 1] + '…':<{width}}{f' {100 * viewed[tag] // counts[tag]:>3}%' if title == 'Sources' else ''} {counts[tag]:>5}", ('filter', tag), 'class:included' if tag in included else 'class:excluded' if tag in excluded else '') for tag in tags[start:start + across] for name in [SHOWN.get(tag[1], tag[1]) if tag[0] == 'history' else tag[1]])))
  return view(deck_title(), body, [] if work else [('Exit', None)], focus=sync_control if work else first if reviews or fresh or more else None, work=work)

def as_fields(values): return {key: value if isinstance(value, TextArea) else text_field(*(value if isinstance(value, tuple) else [value])) for key, value in values.items()}
def form(title, fields, actions, notice='', extra=()):
  fields.update(as_fields(fields))
  return view(title, [*extra, *(item for key, field in fields.items() for item in (Label(key[0].upper() + key[1:]), field)), notice_line(notice)], actions, focus=next(iter(fields.values()), None))

def path_dialog(title, default):
  field = text_field(default)
  if form(title, {'path': field}, [(title, True), ('Close', None)]):
    require(nonblank(field.text), 'Choose a database path.')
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

def replace_tag(values, old, new):
  return list(dict.fromkeys(new if tag == old else tag for tag in values if tag != old or new is not None))

def edit_bank(tag=False):
  data = Store()
  old = next(iter(tag_names(data)), None) if tag else next((q['id'] for q in data.questions), None)
  fields, notice, texts = None, '', lambda: [field.text for field in fields.values()]
  query = text_field()
  while True:
    records = data.definitions if tag else {q['id']: q for q in data.questions}
    names = tag_names(data) if tag else [key for key, q in records.items() if query.text.casefold() in json.dumps(q, ensure_ascii=False).casefold()]
    labels = names if tag else [key + '  ' + records[key]['question'].replace('\n', ' ') for key in names]
    picker = choices(labels, names.index(old) if old in names else 0) if names else Label('No tags.' if tag else 'No questions found.')
    if names: picker.window.height = Dimension(max=6)
    fresh = fields is None
    if fresh:
      if tag: fields = {'name': old or '', 'description': (records.get(old, ''), 4)}
      else:
        q = records.get(old, {})
        fields = dict(id=old or '', question=(q.get('question', ''), 2), choices=('\n'.join(text.replace('\n', '\n  ') for text in q.get('choices', ['', ''])), 4), answer='' if q.get('answer') is None else str(q['answer'] + 1), topic=q.get('topic', ''), tags=', '.join(q.get('tags', [])), note=(q.get('note', ''), 4), pictures='')
    label = 'tag' if tag else 'question'
    actions = [('New' if tag else 'New question', 'new'), ('Save ' + label, 'save'), button('Delete ' + label, 'delete', enabled=old is not None), ('Close', None)]
    extra = [picker] if tag else [Label('Search'), query, button('Find', 'find'), picker, Label('Choices: one per line. Start a line with two spaces to continue the choice above it. Answer: choice number, or blank for Unscored.'), Label(f"Pictures: type file paths to add, with ; between them, or none to remove all. Now: {len(pictures_of(records.get(old, {})))}.")]
    if not tag: actions[-1:-1] = [('Add pictures from a folder', 'pictures')]
    fields = as_fields(fields)
    if fresh: before = texts()
    action = form('Tags' if tag else 'Questions', fields, actions, notice, extra)
    if action is None or isinstance(action, int) or action in ('new', 'find', 'pictures'):
      if not keeps_edits(before, texts()): continue
    if action is None: return
    if isinstance(action, int) or action in ('new', 'find'):
      old = names[action] if isinstance(action, int) else next(iter(names), None) if action == 'find' else None
      fields, notice = None, ''
      continue
    notice = ''
    try:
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
          if description == data.definitions.get(old, ''): description = data.definitions.get(new, '')
        if new is None and not confirm(f'Delete tag "{old}" from all questions?', 'Delete'): continue
        if new == old and description == data.definitions.get(old, ''): continue
        changes = {('question', q['id']): {**q, 'tags': replace_tag(q['tags'], old, new)} for q in data.questions if old is not None and old != new and old in q.get('tags', [])}
        data.change({**changes, **{('tag', name): description if name == new else None for name in (old, new) if name}})
        before = load_filters(data)
        after = tuple(set(replace_tag(values, ('tag', old), ('tag', new) if new is not None else None)) for values in before)
        if before != after: save_filters(data, *after)
        old, fields = new, None
      elif action == 'save' or confirm('Delete this question?', 'Delete'):
        q = None
        if action == 'save':
          q = deepcopy(records.get(old) or dict(id='LOCAL-' + uuid4().hex, sources=[], validation={'status': 'not_checked'}))
          q.update({key: field.text.strip() for key, field in fields.items() if key != 'pictures' and (key != 'id' or field.text.strip())})
          require(not any(row['id'].lower() == q['id'].lower() and row['id'] != old for row in data.questions), 'Another question has this ID.')
          if typed := fields['pictures'].text.strip():
            kept, paths = pictures_of(q), [path for path in typed.split(';') if path.strip()]
            set_pictures(q, [] if typed.lower() == 'none' else kept + [{'src': load_picture(path, picture_room(len(kept) + len(paths)))} for path in paths])
            require(len(pictures_of(q)) < 2 or sum(len(image['src']) for image in pictures_of(q)) <= 56000, 'These pictures are too large together. Remove some or use smaller ones.')
          q['choices'] = [text for part in re.split(r'\n(?=\S)', q['choices']) if (text := part.replace('\n  ', '\n').strip())]
          q['answer'] = int(q['answer']) - 1 if q['answer'].isdecimal() else q['answer'] or None
          q['tags'] = read_tags(q['tags'])
          if q['choices'] != records.get(old, {}).get('choices'): q.pop('choiceImages', None)
          validate(q)
          if old in records and any(q[key] != records[old][key] for key in ('question', 'choices', 'answer')):
            reminder = 'Edited locally. Recheck the answer.'
            q.update(validation={key: value for key, value in {**q['validation'], 'status': 'not_checked'}.items() if key != 'quote'}, note=q['note'] if reminder in q['note'] else (q['note'] + '\n' + reminder).strip())
        filled = lambda q: q and {**q, **{key: q.get(key) or empty for key, empty in (('topic', ''), ('note', ''), ('tags', []))}}  # An empty one is the same as none.
        if filled(q) != filled(records.get(old)): data.change({**({('question', old): None} if old else {}), **({('question', q['id']): q} if q else {})}, renamed=(old, q['id']) if q and old and q['id'] != old else None)
        old, fields = q['id'] if q else None, None
    except Exception as error: notice = str(error)

# A PDF on this computer is typed as C:\\folder\\file.pdf and stored as a file:/// address, like in the web app.
def readable_link(link): return unquote_to_bytes(link[8:]).decode(errors='replace').replace('/', '\\') if link.lower().startswith('file:///') else link
def stored_link(typed):
  path = re.sub(r"""^["']|["']$""", '', typed.strip())
  return 'file:///' + quote(path.replace('\\', '/'), safe="/;,:@&=+$-_.!~*'()") if re.match(r'[A-Za-z]:[\\/]', path) else path
def split_page(url): return match.groups() if (match := re.fullmatch(r'(.*\.pdf(?:\?[^#]*)?)#page=(\d+)', url, re.I)) else (url, '')
def used_links(data):
  """Every link that backs up an answer and how many questions use it. A page of the manual counts for the manual's link."""
  main = manual_link(data['metadata'].get('manual'))
  used = Counter({main: 0} if main else {})
  for q in data.questions: used.update({split_page(place['url'])[0] if place.get('url') else main for place in places_of(q)} - {None})
  return used
def replace_link(data, old, typed):
  """Replace a link everywhere. Pages and highlights stay."""
  new, manual = stored_link(typed), data['metadata'].get('manual')
  points = lambda place: place.get('url') and split_page(place['url'])[0] == old
  users, main = [q for q in data.questions if any(map(points, q['validation'].get('pointers', [])))], old == manual_link(manual)
  require(valid_link(new), 'Use a link that starts with https://, or a PDF on this computer, such as C:\\folder\\file.pdf.')
  require(new.startswith('https://') or local_manual(new), 'There is no such file on this computer.')
  require(re.search(r'\.pdf($|[?#])', new, re.I) or not main and not any(points(place) and split_page(place['url'])[1] for q in users for place in q['validation']['pointers']), 'Questions point at pages of this link, so the new one has to be a PDF.')
  if new == old: return
  # A copy on this computer opens where it can. Other devices keep using the online one.
  if main: manual = {**({**manual, 'local': new} if local_manual(new) else {'url': new, **({'page_offset': manual['page_offset']} if 'page_offset' in manual else {})}), 'edited': clock()}
  def moved(place):
    if not points(place): return place
    page, rest = split_page(place['url'])[1], {key: value for key, value in place.items() if key != 'url'}
    return {'page': int(page), **rest} if page and new == manual_link(manual) else {'url': new + (f'#page={page}' if page else ''), **rest}
  data.change({('question', q['id']): {**q, 'validation': {**q['validation'], 'pointers': [*map(moved, q['validation']['pointers'])]}} for q in users}, manual=manual if main else None)
def edit_links():
  data, picked, notice = Store(), 0, ''
  while used := used_links(data).most_common():
    picked = min(picked, len(used) - 1)
    link = used[picked][0]
    picker, fields = choices([f"{readable_link(url)}  {plural(number, 'question')}" for url, number in used], picked), {'link': readable_link(link)}
    action = form('Links', fields, [('Replace', 'save', 'class:primary'), ('Close', None)], notice, [picker, Label('Replacing a link replaces it in all questions. Pages and highlights stay.')])
    if (action is None or isinstance(action, int)) and not keeps_edits(readable_link(link), fields['link'].text): continue
    if action is None: return
    notice = ''
    if isinstance(action, int): picked = action
    else:
      try: replace_link(data, link, fields['link'].text)
      except Exception as error: notice = str(error)
  message('No links.', 'Links')

def keyring_value(name, remove=False):
  try:
    import keyring
    value = keyring.get_password('practice', name) or ''
  except ImportError: return ''
  except keyring.errors.NoKeyringError: return ''
  if value and remove: keyring.delete_password('practice', name)
  return value

SYNC_METHODS = {'Off': 'Your progress stays on this computer.', 'File': 'Sync saves a copy of this deck with your progress, where you choose. Loading one adds its progress to yours or replaces it.', 'Link': 'Opens a deck file you choose, such as one in a cloud folder, and saves every answer in it.', 'Nostr': 'Use the same Nostr account and relay on every device.'}
def sync_method(): return 'Link' if BANK != LOCAL_BANK else 'Nostr' if keyring_value('relay') else 'File' if read_ui().get('sync') == 'File' else 'Off'
def save_copy(data):
  path = path_dialog('Save', BANK)
  if path and path.is_dir(): path /= BANK.name
  if path is None or path != BANK and path.exists() and not confirm(f'Replace {path.name}?', 'Replace'): return ''
  data.change()
  if path != BANK:
    with locked(path): write_database(path, {**data, 'metadata': {**data['metadata'], 'title': deck_title()}})
  return f'Saved {path.name}.'

def same_deck(data, other):
  require(other['metadata'].get('deck') == data['metadata'].get('deck') and {q['id'] for q in data.questions} & {q['id'] for q in other.questions}, 'This file belongs to another deck. Put it in this folder and open it in Decks.')

def link_file(data, path):
  """Keep the deck in another file from now on. It gets the answers and edits it doesn't have yet."""
  global BANK
  same_deck(data, read_deck(path))
  before, BANK = BANK, path
  try:
    linked = Store()
    edits = {key: row for key, row in data.records.items() if 'updated' in row and rank(row) > rank(linked.records.get(key, {}))}
    if edits: linked.change(edits, imported=True)
    linked.update(merge_progress(progress_of(linked), progress_of(data)))
    linked.change(progress=True)
  except BaseException:
    BANK = before
    raise
  save_ui(link=str(path))
  return linked

def load_copy(data, replace):
  """Add a file's progress to this deck, or replace this deck's. The questions stay as they are."""
  path = path_dialog('Load', files_folder())
  if path is None: return ''
  loaded, ids = read_deck(path), {q['id'] for q in data.questions}
  same_deck(data, loaded)
  own, new = progress_of(data), progress_of(loaded)
  new['tracking'] = {key: row for key, row in new['tracking'].items() if key in ids}
  answered = lambda rows: plural(sum(not unanswered(row) for row in rows.values()), 'answered question')
  replace = replace and sync_method() != 'Nostr'  # The next sync would bring back whatever it replaced.
  if replace and not confirm(f"Replace your progress ({answered(own['tracking'])}) with this file's ({answered(new['tracking'])})?", 'Replace'): return ''
  # Loading a file means you want its records back, so an earlier reset that would drop them no longer counts.
  own['resets'], new['resets'] = {field: [clock(), 0] if any(valid_time(at) and read_time(at) <= before for at in times_of(new, field)) else [made, before] for field, (made, before) in read_resets(own.get('resets')).items()}, {}
  merged = {**new, 'resets': {}, 'exams': read_scores(new.get('exams'))} if replace else {**merge_progress(own, new), **({'study': own['study']} if own.get('study') else {})}
  data.update({key: merged[key] for key in ('tracking', 'resets', 'exams', 'study') if key in merged}, filters=new['filters'], filters_updated=clock())
  data.change(progress=True)
  return 'Loaded. ' + ('Your progress was replaced.' if replace else 'Its progress was added to yours.')
def times_of(progress, field):
  if field == 'exams': return [row['at'] for row in read_scores(progress.get('exams'))]
  return [event['at'] if isinstance(event, dict) else event for row in progress['tracking'].values() for event in ([row['viewed']] if field == 'viewed' and row.get('viewed') else row.get(field) or [])]

def settings(data):
  global BANK
  method = sync_method()
  relay = text_field(os.environ.get('NOSTR_RELAY') or keyring_value('relay') or 'wss://relay.primal.net')
  account = text_field(password=True)
  notice, typed = '', lambda: (method, relay.text, account.text)
  before = typed()
  while True:
    fields = {'relay URL': relay, 'private key (blank keeps the saved account in your OS keyring)': account} if method == 'Nostr' else {}
    action = form('Options', fields, [('Save', 'save', 'class:primary'), *([('Load and add', 'add'), ('Load and replace', 'replace'), ('Save a copy', 'copy')] if method == 'File' else []), ('Close', None)], notice, [tab_row(('Study', 'Sync'), 'Sync'), row(Label('Sync method:', dont_extend_width=True), *((('✓ ' if name == method else '  ') + name, name, 'class:included' if name == method else '') for name in SYNC_METHODS)), Label(SYNC_METHODS[method])])
    if action in SYNC_METHODS:
      method, notice = action, ''
      continue
    if (action is None or isinstance(action, tuple)) and not keeps_edits(before, typed()): continue
    if isinstance(action, tuple): return data, action[1]
    previous = {}
    try:
      if action is None: return data, None
      if action in ('copy', 'add', 'replace'):
        notice = save_copy(data) if action == 'copy' else load_copy(data, action == 'replace')
        if notice and sync_method() == 'Off':  # Using a file by hand makes that the sync method.
          save_ui(sync='File')
          before = typed()
        continue
      if method in ('Off', 'File'): keyring_value('relay', remove=True)
      elif method == 'Nostr':
        import keyring
        from nostr_sdk import Keys
        url, secret = relay.text.strip(), account.text.strip() or keyring_value('nostr')
        require(url.startswith('wss://') and len(url) > 6, 'Use a wss:// relay URL.')
        require(secret, 'Enter a Nostr private key.')
        Keys.parse(secret)
        previous = {name: keyring.get_password('practice', name) for name in ('nostr', 'relay')}
        for name, value in (('nostr', secret), ('relay', url)):
          keyring.set_password('practice', name, value)
      else:
        path = path_dialog('Choose a file', BANK)
        if path is None: continue
        linked = link_file(data, path)
        keyring_value('relay', remove=True)
        return linked, None
      save_ui(sync=method, link=None)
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
  global BANK, LOCAL_BANK
  require(sys.stdin.isatty(), "Run this script in an interactive terminal.")
  if not BANK.exists(): BANK = LOCAL_BANK = next(iter(deck_files()), BANK)
  notice = ''
  if link := read_ui().get('link'):
    try: read_deck(Path(link))
    except (OSError, ValueError) as error: notice = f"{error} This is the copy on this computer. Link the file again in Options."
    else: BANK = Path(link)
  try: data = Store()
  except (OSError, ValueError) as error: raise SystemExit(f'Cannot read {BANK.name}: {error}') from None
  with suppress(KeyboardInterrupt):
    while (action := home(data, notice)) is not None:
      notice = ''
      try:
        if action in ('today', 'practice', 'exam', 'boss'):
          while test(data, action) == 'start': pass
        elif action == 'sync' and sync_method() == 'File': notice = save_copy(data)
        elif action == 'options' or action == 'sync' and (BANK != LOCAL_BANK or not keyring_value('relay')): data = options(data, 'Study' if action == 'options' else 'Sync')
        elif action == 'sync': notice = home(data, work=lambda: sync_all(data))
        elif action == 'history': history(data)
        elif action == 'ready': message(ready_text(data, read_study(data)), 'Readiness')
        elif action == 'decks': data = open_deck() or data
        elif action == 'help': message(HELP, 'Help')
        elif action == 'fold': save_ui(filters_open=not filters_open())
        elif action[0] == 'reset':
          if not confirm(f'Reset “{SHOWN.get(action[1], action[1])}” on all devices?', 'Reset'): continue
          mark_reset(data, action[1])
          for identity, record in list(data['tracking'].items()):
            record.pop(action[1], None)
            if action[1] == 'skipped' and unanswered(record): record.pop('viewed', None)
            if not record: del data['tracking'][identity]
          data.change(progress=True)
        else:
          tag = action[1]
          included, excluded = load_filters(data)
          target = (None if tag == UNIQUE else excluded) if tag in included else None if tag in excluded else included
          if tag is None: included.clear()
          else:
            included.discard(tag)
            excluded.discard(tag)
            if target is not None: target.add(tag)
          save_filters(data, included, excluded)
      except Exception as error: notice = str(error)

if __name__ == "__main__": main()
