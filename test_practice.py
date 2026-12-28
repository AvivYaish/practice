#!/usr/bin/env python3
"""Tests for practice.py, and for index.html and db.json when they sit beside it.

Put this file next to practice.py and run it:
  python test_practice.py                 stops at the first failure
  python test_practice.py Pictures sync   only tests with these words in their names
  python test_practice.py --all           keeps going after a failure
Tests that failed last time come first, then the quickest. They run side by side only when that saves time.
`python -m unittest` and pytest work too.
It needs what practice.py needs: prompt_toolkit and filelock. Pillow and Node.js are used by one test each, which is skipped without them.
The WebApp tests open index.html in Chrome, Edge or Chromium. They are skipped without Playwright: python -m pip install playwright
Every test works in a temporary folder, so your decks, progress and saved screen state are never touched.
"""
import importlib.util, time
from contextlib import contextmanager, nullcontext
from copy import deepcopy
from datetime import datetime, timedelta, timezone
from pathlib import Path
from types import SimpleNamespace
from unittest import mock
from functools import lru_cache
from multiprocessing import Pool
from time import perf_counter
import base64, gzip, io, json, os, re, shutil, subprocess, sys, tempfile, unittest, zlib

import practice

HERE = Path(__file__).resolve().parent
DAY = practice.DAY


def question(key="Q1", answer=0, **extra):
  return {"id": key, "question": f"Question {key}?", "choices": ["Yes", "No", "Maybe"], "answer": answer, "tags": [], "sources": [], "validation": {"status": "not_checked"}, **extra}


def stamp(day=0, hour=12, minute=0):
  """An answer time on a fixed local day, written the way the apps store it."""
  return (datetime(2027, 3, 1, hour, minute) + timedelta(days=day)).astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def millis(day=0, hour=12, minute=0):
  return int((datetime(2027, 3, 1, hour, minute) + timedelta(days=day)).timestamp() * 1000)


def right(*days, **extra): return [{"at": stamp(day), **extra} for day in days]
def wrong(*days, answer="No"): return [{"at": stamp(day), "answer": answer} for day in days]


@contextmanager
def at(day=0, hour=12):
  with mock.patch.object(practice, "clock", lambda: millis(day, hour)): yield


class DeckCase(unittest.TestCase):
  """Gives each test its own folder with a deck file that practice.py reads and writes."""
  def setUp(self):
    folder = tempfile.TemporaryDirectory()
    self.addCleanup(folder.cleanup)
    self.folder = Path(folder.name)
    self.bank = self.folder / "db.json"
    for name, value in (("BANK", self.bank), ("UI_STATE", self.folder / "practice.ui"), ("SYNC_STATE", self.folder / "practice.sync"), ("files_folder", lambda: self.folder), ("KEYS", {"key": "", "relay": "", "nostr": ""})):
      patch = mock.patch.object(practice, name, value)
      patch.start()
      self.addCleanup(patch.stop)

  def deck(self, questions=None, **extra):
    raw = {"metadata": {"title": "Test"}, "questions": questions if questions is not None else [question("Q1"), question("Q2", 1), question("Q3", None)], **extra}
    practice.write_database(self.bank, {**deepcopy(practice.DEFAULT_PROGRESS), **raw})
    return practice.Store()

  def saved(self): return json.loads(self.bank.read_text(encoding="utf-8"))


class Waits(unittest.TestCase):
  def test_parse_wait_reads_days_and_shorter_waits(self):
    self.assertEqual(practice.parse_wait("1d"), (1, 0))
    self.assertEqual(practice.parse_wait(" 2 weeks "), (14, 0))
    self.assertEqual(practice.parse_wait("5h"), (0, 5 * 60 * practice.MINUTE))
    self.assertEqual(practice.parse_wait("30 min"), (0, 30 * practice.MINUTE))
    self.assertEqual(practice.parse_wait("1.5d"), (0, 1.5 * DAY))

  def test_parse_wait_rejects_what_is_not_a_wait(self):
    for text in ("", "0d", "soon", "3", "d", "-1d", "3 years", None, 5): self.assertIsNone(practice.parse_wait(text), text)

  def test_after_moves_to_midnight_for_days_and_adds_time_otherwise(self):
    self.assertEqual(practice.after(millis(0, 15), "1d"), millis(1, 0))
    self.assertEqual(practice.after(millis(0, 15), "2h"), millis(0, 17))

  def test_when_describes_a_time(self):
    with at(0, 12):
      self.assertEqual(practice.when(None), "later")
      self.assertEqual(practice.when(millis(0, 11)), "now")
      self.assertEqual(practice.when(millis(0, 18, 30)), "today at 18:30")
      self.assertEqual(practice.when(millis(1, 0)), "tomorrow")
      self.assertEqual(practice.when(millis(5, 0)), "in 5 days")


class StudySettings(unittest.TestCase):
  def test_every_default_fits_its_rule(self):
    for rule in practice.RULES: self.assertTrue(practice.fits(rule, practice.setting(practice.STUDY, rule[1])), rule[0])

  def test_fits_checks_ranges_dates_waits_and_periods(self):
    rules = {rule[1]: rule for rule in practice.RULES}
    self.assertTrue(practice.fits(rules["newPerDay"], 0))
    self.assertFalse(practice.fits(rules["newPerDay"], 501))
    self.assertFalse(practice.fits(rules["newPerDay"], True))
    self.assertFalse(practice.fits(rules["newPerDay"], "10"))
    self.assertTrue(practice.fits(rules["exam"], ""))
    self.assertTrue(practice.fits(rules["exam"], "2027-01-31"))
    self.assertFalse(practice.fits(rules["exam"], "2027-02-31"))
    self.assertFalse(practice.fits(rules["exam"], "31/01/2027"))
    self.assertTrue(practice.fits(rules["right"], ["1d", "3d"]))
    self.assertFalse(practice.fits(rules["right"], []))
    self.assertFalse(practice.fits(rules["right"], ["1d", "later"]))
    self.assertFalse(practice.fits(rules["right"], [["1d"]]))
    self.assertFalse(practice.fits(rules["wrong.after"], {"days": 1}))
    self.assertTrue(practice.fits(rules["streak.per"], "month"))
    self.assertFalse(practice.fits(rules["streak.per"], "year"))

  def test_read_study_keeps_valid_settings_and_ignores_the_rest(self):
    study = practice.read_study({"study": {"feedback": False, "newPerDay": 25, "maxReviews": 0, "wrong": {"gap": 3, "after": "never"}, "right": ["2d"], "mock": "broken"}})
    self.assertIs(study["feedback"], False)
    self.assertEqual(study["newPerDay"], 25)
    self.assertEqual(study["maxReviews"], practice.STUDY["maxReviews"])
    self.assertEqual(study["wrong"], {"gap": 3, "after": "1d"})
    self.assertEqual(study["right"], ["2d"])
    self.assertEqual(study["mock"], practice.STUDY["mock"])

  def test_read_study_without_settings_gives_the_defaults_as_a_copy(self):
    study = practice.read_study({})
    self.assertEqual(study, practice.STUDY)
    study["wrong"]["gap"] = 99
    self.assertEqual(practice.STUDY["wrong"]["gap"], 5)


class Pictures(DeckCase):
  def test_packing_stores_each_picture_once_and_unpacking_restores_it(self):
    src = "data:image/png;base64,AAAA"
    data = {"questions": [question("Q1", image={"src": src, "alt": "A sign"}), question("Q2", image={"src": src}), question("Q3", choiceImages=[{"src": "data:image/gif;base64,BBBB"}, None, None])]}
    packed = practice.pack_pictures(data)
    self.assertEqual(packed["pictures"], {"0": src, "1": "data:image/gif;base64,BBBB"})
    self.assertEqual([q["image"]["src"] for q in packed["questions"][:2]], ["#0", "#0"])
    self.assertEqual(packed["questions"][2]["choiceImages"], [{"src": "#1"}, None, None])
    self.assertEqual(data["questions"][0]["image"]["src"], src, "packing must not change the open deck")
    self.assertEqual(practice.unpack_pictures(json.loads(json.dumps(packed)))["questions"], data["questions"])

  def test_a_question_can_have_several_pictures(self):
    images = [{"src": "data:image/png;base64,AAAA"}, {"src": "data:image/png;base64,BBBB", "when": "answer"}, {"src": "data:image/png;base64,CCCC", "when": "question"}]
    q = question("Q1")
    practice.set_pictures(q, images)
    practice.validate(q)
    self.assertEqual((q["image"], q["images"]), (images[0], images[1:]))
    self.assertEqual(practice.pictures_of(q), images)
    self.assertEqual(practice.pictures_of(q, "question"), [images[0], images[2]])
    packed = practice.pack_pictures({"questions": [q]})
    self.assertEqual([image["src"] for image in packed["questions"][0]["images"]], ["#1", "#2"])
    self.assertEqual(practice.unpack_pictures(json.loads(json.dumps(packed)))["questions"], [q])
    practice.set_pictures(q, [])
    self.assertFalse({"image", "images"} & set(q))
    with self.assertRaises(ValueError): practice.validate(question(images=[None]))

  def test_more_markdown_shows_as_plain_text(self):
    self.assertEqual(practice.plain("> ==hot==\n| a | b |\n|---|---|\n| 1 | 2 |\n![Sign](1) \\*x\\*"), "  hot\n| a | b |\n| 1 | 2 |\n[Sign] *x*")
    self.assertEqual(practice.plain("- a\n  - b"), "• a\n  • b")

  def test_markdown_shows_as_plain_text(self):
    self.assertEqual(practice.plain("# Head\n- **bold *and* more**\n~~old~~ `code` [site](https://a.example/x)"), "Head\n• bold and more\nold code site (https://a.example/x)")
    self.assertEqual(practice.plain("Stop ____ feet, 2 * 3 * 4"), "Stop ____ feet, 2 * 3 * 4")
    self.assertEqual(practice.choice_texts(question(choices=["**Yes**", "No"]))[0], "Yes")

  def test_valid_picture(self):
    self.assertTrue(practice.valid_picture(None))
    self.assertTrue(practice.valid_picture({"src": "data:image/svg+xml,%3Csvg/%3E", "alt": "x", "when": "answer"}))
    self.assertFalse(practice.valid_picture({"src": "https://example.com/a.png"}))
    self.assertFalse(practice.valid_picture({"src": "data:image/png;base64,AAAA", "when": "never"}))
    self.assertFalse(practice.valid_picture({"src": "data:image/png;base64,AAAA", "alt": 3}))

  def test_picture_bytes_reads_both_kinds_of_data_link(self):
    self.assertEqual(practice.picture_bytes("data:image/png;base64," + base64.b64encode(b"abc").decode()), b"abc")
    self.assertEqual(practice.picture_bytes("data:image/svg+xml,%3Csvg%3E"), b"<svg>")

  def test_load_picture_keeps_a_small_file_as_it_is(self):
    path = self.folder / "sign.svg"
    path.write_bytes(b"<svg xmlns='http://www.w3.org/2000/svg'/>")
    self.assertEqual(practice.load_picture(f'"{path}"'), "data:image/svg+xml;base64," + base64.b64encode(path.read_bytes()).decode())

  def test_load_picture_refuses_other_files_and_oversized_svg(self):
    (self.folder / "notes.txt").write_text("x")
    with self.assertRaisesRegex(ValueError, "SVG, PNG"): practice.load_picture(self.folder / "notes.txt")
    (self.folder / "big.svg").write_bytes(b"<svg>" + b" " * 60000 + b"</svg>")
    with self.assertRaisesRegex(ValueError, "too large"): practice.load_picture(self.folder / "big.svg")

  def test_load_picture_shrinks_a_large_photo(self):
    try: from PIL import Image
    except ImportError: self.skipTest("Pillow is not installed")
    import random
    noise = random.Random(1)
    Image.frombytes("RGB", (900, 900), noise.randbytes(900 * 900 * 3)).save(self.folder / "photo.png", compress_level=0)
    src = practice.load_picture(self.folder / "photo.png")
    self.assertTrue(src.startswith("data:image/jpeg;base64,"))
    self.assertLessEqual(len(src), 45000)

  def test_add_pictures_matches_file_names_to_question_ids(self):
    data = self.deck()
    (self.folder / "pictures").mkdir()
    (self.folder / "pictures" / "q1.SVG").write_bytes(b"<svg/>")
    (self.folder / "pictures" / "other.svg").write_bytes(b"<svg/>")
    self.assertEqual(practice.add_pictures(data, self.folder / "pictures"), "Added 1 picture.")
    self.assertTrue(data.questions[0]["image"]["src"].startswith("data:image/svg+xml;base64,"))
    self.assertNotIn("image", data.questions[1])
    self.assertEqual(self.saved()["questions"][0]["image"]["src"], "#0")
    (self.folder / "empty").mkdir()
    with self.assertRaisesRegex(ValueError, "No picture name"): practice.add_pictures(data, self.folder / "empty")


class Validation(unittest.TestCase):
  def test_a_question_has_two_or_more_choices(self):
    for count in (2, 5, 30): practice.validate(question(choices=[f"Choice {i}" for i in range(count)], answer=count - 1))
    with self.assertRaises(ValueError): practice.validate(question(choices=["Only one"]))
    with self.assertRaises(ValueError): practice.validate(question(overlap={"a": 1}))
    practice.validate(question(choices=["One\n- a\n- b", "Two"], answer=0))

  def test_a_source_is_a_page_a_web_address_or_a_pdf_on_this_computer(self):
    for url in ("https://example.com/a", "file:///Z:/a%20b/manual.pdf", "file:///C:/manual.pdf#page=3"): self.assertTrue(practice.valid_link(url), url)
    for url in ("http://example.com", "file:///C:/notes.txt", "file://server/a.pdf", "javascript:alert(1)", None): self.assertFalse(practice.valid_link(url), url)


  def test_a_plain_question_is_valid(self): practice.validate(question())

  def test_broken_questions_are_refused(self):
    broken = {
      "no text": {"question": " "}, "one choice": {"choices": ["Yes"]},
      "repeated choice": {"choices": ["Yes", " yes "]}, "answer out of range": {"answer": 3}, "answer as text": {"answer": "0"},
      "answer as a boolean": {"answer": True}, "blank tag": {"tags": [" "]}, "no sources": {"sources": None},
      "source without a URL": {"sources": [{"name": "x"}]}, "no validation": {"validation": None}, "page as text": {"validation": {"pages": ["12"]}},
      "quote without a page": {"validation": {"quote": {"text": "x"}}}, "picture from the web": {"image": {"src": "https://example.com/x.png"}}, "topic as a number": {"topic": 3}}
    for name, change in broken.items():
      with self.subTest(name), self.assertRaises(ValueError): practice.validate(question(**change))

  def test_an_answer_must_be_present_even_when_it_is_null(self):
    practice.validate(question(answer=None))
    q = question()
    del q["answer"]
    with self.assertRaises(ValueError): practice.validate(q)

  def test_blank_tags_pass_only_when_reading_a_file(self):
    practice.validate(question(tags=[""]), allow_blank_tags=True)
    with self.assertRaises(ValueError): practice.validate(question(tags=[""]))

  def test_valid_filters(self):
    self.assertTrue(practice.valid_filters({"included": [["tag", "A"]], "excluded": [["history", "Wrong"], ["source", "S"]]}))
    for filters in (None, {"included": []}, {"included": [["topic", "A"]], "excluded": []}, {"included": [["tag", ""]], "excluded": []}, {"included": [("tag", "A")], "excluded": []}):
      self.assertFalse(practice.valid_filters(filters), filters)

  def test_damaged_files_do_not_stop_the_app(self):
    """Impossible dates are skipped, and a wrong shape is refused with a message."""
    self.assertEqual(practice.attempts({"correct": [{"at": at} for at in ("0001-01-01T00:00:00Z", "9999-12-31T23:59:59Z", "no date")]}), [])
    for metadata in (None, 5, {"sync_edits": 5}, {"sync_edits": {"tags": True}}, {"tag_definitions": []}):
      practice.unpack_pictures({"metadata": metadata, "questions": [{"tags": [[]]}, 5]})

  def test_the_code_runs_on_python_3_9(self):
    """Before Python 3.12, an f-string can't use its own quotes again inside its braces."""
    if sys.version_info < (3, 12): return  # Importing it was the test.
    import tokenize
    quotes = []
    with (HERE / "practice.py").open("rb") as file:
      for token in tokenize.tokenize(file.readline):
        name, text = tokenize.tok_name[token.type], token.string
        if name in ("STRING", "FSTRING_START") and quotes: self.assertNotEqual(text.lstrip("rRbBfFuU")[:1], quotes[-1], f"line {token.start[0]}")
        if name == "FSTRING_START": quotes.append(text.lstrip("rRbBfFuU"))
        elif name == "FSTRING_END": quotes.pop()

  def test_small_checks(self):
    self.assertTrue(practice.hex32("0123456789abcdef" * 2))
    self.assertFalse(practice.hex32("0123456789ABCDEF" * 2))
    self.assertFalse(practice.hex32("abc"))
    self.assertTrue(practice.valid_time("2027-03-01T12:00:00Z"))
    self.assertFalse(practice.valid_time("yesterday"))
    self.assertFalse(practice.valid_time(None))
    self.assertEqual(practice.read_time("1970-01-01T00:00:01Z"), 1000)


class Database(DeckCase):
  def test_a_new_id_takes_the_progress_along(self):
    data = self.deck(tracking={"Q1": {"viewed": stamp(0), "correct": right(0)}, "Q2": {"viewed": stamp(1)}})
    data.change({("question", "Q1"): None, ("question", "NEW"): {**data.questions[0], "id": "NEW"}}, renamed=("Q1", "NEW"))
    self.assertEqual({q["id"] for q in data.questions}, {"NEW", "Q2", "Q3"})
    self.assertEqual(self.saved()["tracking"], {"NEW": {"viewed": stamp(0), "correct": right(0)}, "Q2": {"viewed": stamp(1)}})

  def test_a_new_file_gets_empty_progress_and_the_default_filters(self):
    self.bank.write_text(json.dumps({"questions": [question()]}), encoding="utf-8")
    data = practice.Store()
    self.assertEqual(data["tracking"], {})
    self.assertEqual(practice.load_filters(data), (set(), set(practice.EXCLUDED)))
    self.assertEqual(data["metadata"], {})

  def test_a_file_with_a_byte_order_mark_opens(self):
    self.bank.write_text(json.dumps({"questions": [question()]}), encoding="utf-8-sig")
    self.assertEqual(len(practice.Store().questions), 1)

  def test_bad_files_are_refused(self):
    bad = [[], {"questions": "none"}, {"questions": [question("A"), question("A")]}, {"questions": [question(answer=7)]}, {"questions": [question()], "tracking": []},
      {"questions": [question()], "tracking": {"Q1": {"wrong": [{"at": "x"}]}}}, {"questions": [question()], "metadata": {"manual": "x"}},
      {"questions": [question()], "metadata": {"tag_definitions": {"A": 3}}}, {"questions": [question()], "metadata": {"sync_edits": {"decks": {}}}}]
    for raw in bad:
      with self.subTest(raw=str(raw)[:60]), self.assertRaises(ValueError): practice.Store(deepcopy(raw))

  def test_damaged_filters_do_not_cost_you_the_deck(self):
    for damage in ({"filters": {"included": [], "excluded": [["tag", ""]]}}, {"filters": None}, {"progress_updated": "x"}):
      data = practice.Store({"questions": [question()], "tracking": {"Q1": {"correct": right(0)}}, **damage})
      self.assertEqual((practice.load_filters(data), data["progress_updated"], len(data["tracking"])), ((set(), set(practice.EXCLUDED)), 0, 1))

  def test_write_database_leaves_no_temporary_file_and_ends_with_a_newline(self):
    self.deck()
    self.assertFalse(self.bank.with_suffix(".tmp").exists())
    self.assertTrue(self.bank.read_text(encoding="utf-8").endswith("}\n"))

  def test_saving_progress_writes_it_and_moves_the_clock_forward(self):
    data = self.deck()
    data["tracking"]["Q1"] = {"viewed": stamp(), "correct": right(0)}
    data.change(progress=True)
    self.assertEqual(self.saved()["tracking"]["Q1"]["correct"], right(0))
    first = data["progress_updated"]
    self.assertGreater(first, 0)
    data.change(progress=True)
    self.assertGreater(data["progress_updated"], first)

  def test_progress_saved_by_another_window_is_pooled_not_lost(self):
    one, two = self.deck(), practice.Store()
    one["tracking"]["Q1"] = {"correct": right(0)}
    one.change(progress=True)
    two["tracking"]["Q2"] = {"wrong": wrong(0)}
    two.change(progress=True)
    self.assertEqual(set(two["tracking"]), {"Q1", "Q2"})
    self.assertEqual(set(self.saved()["tracking"]), {"Q1", "Q2"})

  def test_editing_a_question_stamps_it_and_saves_it(self):
    data = self.deck()
    data.change({("question", "Q1"): {**data.questions[0], "question": "Changed?"}})
    self.assertEqual(data.questions[0]["question"], "Changed?")
    self.assertEqual(self.saved()["questions"][0]["question"], "Changed?")
    version = data["metadata"]["sync_edits"]["questions"]["Q1"]
    self.assertEqual(set(version), {"updated", "writer", "address"})
    data.change({("question", "Q1"): {**data.questions[0], "question": "Again?"}})
    again = data["metadata"]["sync_edits"]["questions"]["Q1"]
    self.assertGreater(again["updated"], version["updated"])
    self.assertEqual(again["address"], version["address"], "a question keeps its sync address")

  def test_an_invalid_edit_changes_nothing(self):
    data = self.deck()
    before = self.bank.read_text(encoding="utf-8")
    with self.assertRaises(ValueError): data.change({("question", "Q1"): {**data.questions[0], "choices": ["Only one"]}})
    self.assertEqual(self.bank.read_text(encoding="utf-8"), before)

  def test_deleting_a_question_removes_its_progress(self):
    data = self.deck()
    data["tracking"]["Q1"] = {"correct": right(0)}
    data.change(progress=True)
    data.change({("question", "Q1"): None})
    self.assertEqual([q["id"] for q in data.questions], ["Q2", "Q3"])
    self.assertNotIn("Q1", data["tracking"])
    self.assertNotIn("Q1", self.saved()["tracking"])
    self.assertIsNone(data.records["question", "Q1"]["value"], "the deletion stays on record so sync can pass it on")

  def test_an_edit_is_refused_when_the_file_changed_elsewhere(self):
    one, two = self.deck(), practice.Store()
    one.change({("question", "Q1"): {**one.questions[0], "question": "First?"}})
    with self.assertRaisesRegex(ValueError, "changed elsewhere"): two.change({("question", "Q2"): {**two.questions[1], "question": "Second?"}})

  def test_tag_definitions_hide_deleted_tags(self):
    data = self.deck()
    data.change({("tag", "Signs"): "Road signs", ("tag", "Old"): "Gone soon"})
    data.change({("tag", "Old"): None})
    self.assertEqual(data.definitions, {"Signs": "Road signs"})
    self.assertEqual(practice.tag_names(data), ["Signs"])

  def test_a_save_reads_the_file_again_only_when_something_else_changed_it(self):
    data = self.deck()
    with mock.patch.object(practice, "read_json", side_effect=AssertionError("read again")): data.change(progress=True)
    raw = self.saved()
    raw["tracking"]["Q2"], raw["progress_updated"] = {"correct": right(0)}, data["progress_updated"] + 1
    self.bank.write_text(json.dumps(raw), encoding="utf-8")
    data["tracking"]["Q1"] = {"correct": right(1)}
    data.change(progress=True)
    self.assertEqual(self.saved()["tracking"], {"Q1": {"correct": right(1)}, "Q2": {"correct": right(0)}})

  def test_a_file_that_is_in_use_for_a_moment_is_saved_anyway(self):
    data, replace, tries = self.deck(), Path.replace, []
    def busy(path, target):
      tries.append(path)
      if len(tries) < 3: raise PermissionError("in use")
      return replace(path, target)
    data["tracking"]["Q1"] = {"correct": right(0)}
    with mock.patch.object(Path, "replace", busy), mock.patch.object(practice.time, "sleep"): data.change(progress=True)
    self.assertEqual((len(tries), self.saved()["tracking"]), (3, {"Q1": {"correct": right(0)}}))

  def test_a_deck_that_is_in_use_for_a_moment_is_not_missed(self):
    self.deck()
    path, read, tries = self.folder / "Cars.json", Path.read_text, []
    practice.write_database(path, {"metadata": {"title": "Cars", "deck": "a" * 32}, "questions": []})
    def busy(file, *parts, **options):
      tries.append(file)
      if file == path and tries.count(path) <= allowed: raise PermissionError("in use")
      return read(file, *parts, **options)
    with mock.patch.object(Path, "read_text", busy), mock.patch.object(practice.time, "sleep"):
      allowed = 2
      self.assertIn(path, practice.deck_files())
      allowed = 99
      practice.FILES.clear()
      with self.assertRaisesRegex(PermissionError, "Cars.json is in use"): practice.deck_files()

  def test_a_failed_save_keeps_the_quiz_going(self):
    data, moves, got = self.deck([question("Q1"), question("Q2")]), iter([0, "next", 0, "next"]), []
    with mock.patch.object(practice, "ask", lambda *parts: next(moves)), mock.patch.object(practice, "message"), mock.patch.object(practice, "results", lambda *parts: got.append(parts)):
      with mock.patch.object(practice, "write_database", side_effect=OSError("disk full")): practice.test(data)
    self.assertEqual(len(got[0][4]), 2, "both answers count")
    data.change(progress=True)
    self.assertEqual(set(self.saved()["tracking"]), {"Q1", "Q2"}, "the next save has everything")

  def test_a_failed_edit_leaves_the_open_deck_alone(self):
    data = self.deck()
    with mock.patch.object(practice, "write_database", side_effect=OSError("disk full")), self.assertRaises(OSError): data.change({("tag", "New"): "x"})
    self.assertEqual((data.definitions, data["metadata"]), ({}, {"title": "Test"}))

  def test_unknown_top_level_keys_survive_a_save(self):
    data = self.deck(save_html=True)
    data.change(progress=True)
    self.assertIs(self.saved()["save_html"], True)


class Merging(unittest.TestCase):
  def progress(self, tracking=None, updated=1, **extra):
    return {"updated": updated, "tracking": tracking or {}, "filters": {"included": [], "excluded": []}, **extra}

  def test_answers_from_both_sides_are_pooled_sorted_and_not_repeated(self):
    own = self.progress({"Q1": {"viewed": stamp(1), "wrong": wrong(2), "correct": right(3), "skipped": [stamp(4)]}})
    remote = self.progress({"Q1": {"viewed": stamp(0), "wrong": wrong(2) + wrong(1), "correct": right(3)}, "Q2": {"correct": right(0)}})
    merged = practice.merge_progress(own, remote)["tracking"]
    self.assertEqual(merged["Q1"], {"viewed": stamp(0), "wrong": wrong(1, 2), "correct": right(3), "skipped": [stamp(4)]})
    self.assertEqual(merged["Q2"], {"correct": right(0)})

  def test_a_lucky_guess_mark_wins_over_a_plain_right_answer(self):
    for a, b in ((right(0), right(0, guess=True)), (right(0, guess=True), right(0))):
      merged = practice.merge_progress(self.progress({"Q1": {"correct": a}}), self.progress({"Q1": {"correct": b}}))
      self.assertEqual(merged["tracking"]["Q1"]["correct"], right(0, guess=True))

  def test_a_reset_erases_older_records_on_both_sides_and_keeps_newer_ones(self):
    reset = {"wrong": [millis(1), millis(1)]}
    own = self.progress({"Q1": {"wrong": wrong(0, 2), "correct": right(0)}}, resets=reset)
    remote = self.progress({"Q1": {"wrong": wrong(0)}, "Q2": {"wrong": wrong(0)}})
    merged = practice.merge_progress(own, remote)
    self.assertEqual(merged["tracking"], {"Q1": {"wrong": wrong(2), "correct": right(0)}})
    self.assertEqual(merged["resets"], reset)

  def test_the_filters_changed_last_win(self):
    own = self.progress(filters={"included": [["tag", "A"]], "excluded": []}, filters_updated=5)
    remote = self.progress(filters={"included": [["tag", "B"]], "excluded": []}, filters_updated=9)
    self.assertEqual(practice.merge_progress(own, remote)["filters"]["included"], [["tag", "B"]])
    self.assertEqual(practice.merge_progress(remote, own)["filters"]["included"], [["tag", "B"]])

  def test_the_study_settings_changed_last_win(self):
    own, remote = self.progress(study={"newPerDay": 5, "updated": 9}), self.progress(study={"newPerDay": 7, "updated": 3})
    self.assertEqual(practice.merge_progress(own, remote)["study"]["newPerDay"], 5)
    self.assertEqual(practice.merge_progress(remote, own)["study"]["newPerDay"], 5)
    self.assertEqual(practice.merge_progress(self.progress(), remote)["study"]["newPerDay"], 7)
    self.assertNotIn("study", practice.merge_progress(self.progress(), self.progress()))

  def test_mock_exam_scores_are_pooled_and_cleared_by_a_reset(self):
    score = lambda day: {"at": stamp(day), "right": 40, "total": 50, "pass": 80, "seconds": 600}
    merged = practice.merge_progress(self.progress(exams=[score(2), score(0)]), self.progress(exams=[score(0), score(1), {"at": "bad"}]))
    self.assertEqual([row["at"] for row in merged["exams"]], [stamp(0), stamp(1), stamp(2)])
    cleared = practice.merge_progress(self.progress(exams=[score(0), score(2)], resets={"exams": [millis(1), millis(1)]}), self.progress(exams=[score(0)]))
    self.assertEqual([row["at"] for row in cleared["exams"]], [stamp(2)])

  def test_read_scores_drops_invalid_rows(self):
    good = {"at": stamp(), "right": 3, "total": 5, "pass": 80, "seconds": 9}
    rows = [good, {**good, "right": 6}, {**good, "total": 0}, {**good, "pass": 101}, {**good, "seconds": 1.5}, {**good, "at": "never"}, "text"]
    self.assertEqual(practice.read_scores(rows), [good])
    self.assertEqual(practice.read_scores(None), [])

  def test_read_resets_drops_invalid_rows(self):
    self.assertEqual(practice.read_resets({"wrong": [1, 2], "viewed": [1], "other": [1, 2], "correct": [1, -2], "exams": (3, 4)}), {"wrong": [1, 2]})
    self.assertEqual(practice.read_resets("x"), {})

  def test_rank_orders_edits_by_time_then_writer_then_address(self):
    row = lambda updated, writer, address: {"updated": updated, "writer": writer * 32, "address": address * 32}
    self.assertGreater(practice.rank(row(2, "a", "a")), practice.rank(row(1, "f", "a")))
    self.assertGreater(practice.rank(row(1, "b", "a")), practice.rank(row(1, "a", "a")))
    self.assertGreater(practice.rank(row(1, "a", "a")), practice.rank(row(1, "a", "b")))
    self.assertGreater(practice.rank(row(0, "a", "a")), practice.rank({}))


class Scheduling(unittest.TestCase):
  study = deepcopy(practice.STUDY)

  def test_attempts_lists_answers_oldest_first(self):
    row = {"wrong": wrong(1, answer="Maybe"), "correct": right(0) + right(2, guess=True) + [{"at": "unreadable"}]}
    self.assertEqual(practice.attempts(row), [(millis(0), "right", None), (millis(1), "wrong", "Maybe"), (millis(2), "guess", None)])
    self.assertEqual(practice.attempts(None), [])

  def test_a_new_question_has_no_schedule(self):
    self.assertIsNone(practice.schedule(self.study, "Q1", {}))
    self.assertIsNone(practice.schedule(self.study, "Q1", {"viewed": stamp()}))

  def test_right_answers_climb_the_ladder(self):
    self.assertEqual(practice.schedule(self.study, "Q1", {"correct": right(0)}), (millis(0), millis(1, 0)))
    self.assertEqual(practice.schedule(self.study, "Q1", {"correct": right(0, 1)})[1], millis(4, 0))
    self.assertEqual(practice.schedule(self.study, "Q1", {"correct": right(0, 1, 4)})[1], millis(11, 0))
    self.assertEqual(practice.schedule(self.study, "Q1", {"correct": right(0, 1, 4, 11, 25)})[1], millis(39, 0), "the last wait repeats")

  def test_an_early_right_answer_does_not_climb(self):
    early = {"correct": [{"at": stamp(0, 12)}, {"at": stamp(0, 13)}]}
    self.assertEqual(practice.schedule(self.study, "Q1", early)[1], millis(1, 0))

  def test_a_miss_or_a_lucky_guess_starts_the_ladder_again(self):
    self.assertEqual(practice.schedule(self.study, "Q1", {"correct": right(0, 1), "wrong": wrong(4)})[1], millis(5, 0))
    self.assertEqual(practice.schedule(self.study, "Q1", {"correct": right(0, 1) + right(4, guess=True) + right(5)})[1], millis(6, 0))

  def test_reviews_that_would_land_after_the_exam_move_to_the_days_before_it(self):
    exam = (datetime(2027, 3, 1) + timedelta(days=10)).strftime("%Y-%m-%d")
    study = {**self.study, "exam": exam}
    self.assertEqual(practice.due_after(study, "Q1", millis(0), "3d"), millis(3, 0), "a review before the exam stays put")
    moved = practice.due_after(study, "Q1", millis(5), "14d")
    self.assertIn(moved, [millis(day, 0) for day in (7, 8, 9)])
    self.assertEqual(moved, practice.due_after(study, "Q1", millis(5), "14d"), "the same question always moves to the same day")
    self.assertEqual(practice.due_after(study, "Q1", millis(8), "14d"), millis(22, 0), "answers in the last three days are left alone")

  def test_right_days_counts_separate_days_since_the_last_miss(self):
    self.assertEqual(practice.right_days({"correct": [{"at": stamp(0, 9)}, {"at": stamp(0, 18)}, {"at": stamp(1)}]}), 2)
    self.assertEqual(practice.right_days({"correct": right(0, 1, 3), "wrong": wrong(2)}), 1)
    self.assertEqual(practice.right_days({"correct": right(0) + right(1, guess=True)}), 0)
    self.assertEqual(practice.right_days(None), 0)

  def test_boss_state_counts_misses_and_spaced_hits(self):
    self.assertEqual(practice.boss_state(self.study, {"wrong": wrong(0, 1), "correct": right(2)}), (2, 1, millis(3, 0)))
    same_day = {"wrong": wrong(0), "correct": [{"at": stamp(1, 9)}, {"at": stamp(1, 10)}]}
    self.assertEqual(practice.boss_state(self.study, same_day)[1], 1, "two hits inside one window count once")
    self.assertEqual(practice.boss_state(self.study, {"wrong": wrong(0), "correct": right(1, 2)})[1], 2)
    self.assertEqual(practice.boss_state(self.study, {"wrong": wrong(0, 3), "correct": right(1, 2)})[:2], (2, 0), "a miss restores its health")
    self.assertEqual(practice.boss_state(self.study, {"wrong": wrong(0), "correct": right(1) + right(2, guess=True)})[:2], (1, 0))


class Planning(DeckCase):
  def test_today_plan_splits_due_and_new_questions(self):
    data = self.deck([question(f"Q{i}") for i in range(1, 6)] + [question("Unscored", None)])
    data["tracking"] = {"Q1": {"correct": right(0)}, "Q2": {"wrong": wrong(1)}, "Q3": {"correct": right(2)}}
    with at(3, 12):
      due, fresh, count, more = practice.today_plan(data, practice.read_study(data))
    self.assertEqual([q["id"] for q in due], ["Q1", "Q2", "Q3"], "the most overdue comes first")
    self.assertEqual([q["id"] for q in fresh], ["Q4", "Q5"], "unscored questions are never scheduled")
    self.assertEqual(count, 2)

  def test_new_questions_started_today_count_against_the_daily_limit(self):
    data = self.deck([question(f"Q{i}") for i in range(1, 9)])
    data["study"] = {"newPerDay": 3}
    data["tracking"] = {"Q1": {"correct": [{"at": stamp(0, 9)}]}, "Q2": {"correct": [{"at": stamp(0, 9)}]}, "Q3": {"wrong": wrong(-2)}}
    with at(0, 12):
      due, fresh, count, more = practice.today_plan(data, practice.read_study(data))
    self.assertEqual([q["id"] for q in due], ["Q3"])
    self.assertEqual((len(fresh), count), (5, 1))

  def test_with_nothing_due_and_the_limit_used_up_more_new_questions_are_offered(self):
    data = self.deck([question(f"Q{i}") for i in range(1, 9)])
    data["study"] = {"newPerDay": 2}
    data["tracking"] = {"Q1": {"correct": [{"at": stamp(0, 9)}]}, "Q2": {"correct": [{"at": stamp(0, 9)}]}}
    with at(0, 12): _, fresh, count, more = practice.today_plan(data, practice.read_study(data))
    self.assertEqual((count, len(more)), (0, 2), "today is done, so these are extra")
    self.assertTrue(all(q in fresh for q in more))

  def test_results_count_only_questions_that_have_an_answer(self):
    data, shown = self.deck([question("Q1"), question("Q2", None)]), []
    show = lambda answers: practice.results(data, "practice", practice.read_study(data), data.questions, answers, "Ended early.", 9)
    with mock.patch.object(practice, "view", lambda title, body, *rest, **options: shown.append((title, body[0].text))):
      show([data.questions[0]["answer"], 0])
      show([])
    self.assertEqual(shown, [("Ended early", "1 of 1 right."), ("Ended early", "Nothing answered.")])

  def test_with_everything_resting_the_ones_not_seen_for_longest_come_up(self):
    data = self.deck([question(f"Q{i}") for i in range(1, 4)])
    data["study"] = {"newPerDay": 2}
    data["tracking"] = {f"Q{i}": {"correct": [{"at": stamp(0, hour)}]} for i, hour in ((1, 11), (2, 9), (3, 10))}
    with at(0, 12):
      due, fresh, count, more = practice.today_plan(data, practice.read_study(data))
    self.assertEqual((due, fresh, count), ([], [], 0))
    self.assertEqual([q["id"] for q in more], ["Q2", "Q3"])

  def test_overlaps_list_the_other_questions_and_hide_answers_until_answered(self):
    data = self.deck([{**question(f"Q{i}"), "overlap": "Q1"} for i in (1, 2)] + [question("Q3")])
    data["tracking"] = {"Q2": {"wrong": wrong(0)}}
    first, _, alone = data.questions
    self.assertEqual([q["id"] for q in practice.overlaps(data, first)], ["Q2"])
    self.assertEqual(practice.overlaps(data, alone), [])
    self.assertNotIn("Answer:", practice.overlaps_text(data, first, False))
    self.assertRegex(practice.overlaps_text(data, first, True), r"(?s)^✗ .*✓ Answer:")

  def test_boss_plan_finds_bosses_that_can_be_hit(self):
    data = self.deck([question(f"Q{i}") for i in range(1, 5)])
    data["tracking"] = {"Q1": {"wrong": wrong(0)}, "Q2": {"wrong": wrong(0, 1)}, "Q3": {"wrong": wrong(0), "correct": right(1, 2)}, "Q4": {"wrong": wrong(0), "correct": right(3)}}
    with at(3, 13):
      ready, minis, extra = practice.boss_plan(data, practice.read_study(data))
    self.assertEqual([q["id"] for q in ready], ["Q2", "Q1"], "the most missed comes first")
    self.assertEqual(extra, [], "nothing extra while a boss is ready")

  def test_boss_round_keeps_going_when_no_boss_is_ready(self):
    data = self.deck([question(f"Q{i}") for i in range(1, 4)])
    study = practice.read_study(data)
    ids = lambda: sorted(q["id"] for q in practice.boss_round(data, study))
    with at(3, 13):
      self.assertEqual(ids(), [], "without a miss there is nothing to replay")
      data["tracking"] = {"Q1": {"wrong": wrong(0)}, "Q2": {"wrong": wrong(0), "correct": right(3)}, "Q3": {"wrong": wrong(0), "correct": right(1, 2)}}
      self.assertEqual(ids(), ["Q1"], "a boss that can be hit comes first")
      data["tracking"].pop("Q1")
      self.assertEqual(ids(), ["Q2"], "then the resting ones")
      data["tracking"].pop("Q2")
      self.assertEqual(ids(), ["Q3"], "then the defeated ones")

  def test_skipped_questions_are_mini_bosses(self):
    data = self.deck([question(f"Q{i}") for i in range(1, 41)] + [question("Unscored", None)])
    study = practice.read_study(data)
    count = lambda: (lambda keys: (sum(int(key[1:]) <= 20 for key in keys), sum(int(key[1:]) > 20 for key in keys)))([q["id"] for q in practice.boss_round(data, study)])
    bosses, minis = {f"Q{i}": {"wrong": wrong(0)} for i in range(1, 21)}, {f"Q{i}": {"viewed": stamp(0), "skipped": [stamp(0)]} for i in range(21, 41)}
    with at(3, 13):
      data["tracking"] = {**bosses, **minis, "Unscored": {"viewed": stamp(0)}}
      self.assertEqual(count(), (10, 5), "15 places, 5 of them kept for mini bosses")
      data["tracking"] = {**bosses, "Q21": minis["Q21"]}
      self.assertEqual(count(), (14, 1), "full bosses take the places that are left")
      data["tracking"] = {"Q1": bosses["Q1"], **minis}
      self.assertEqual(count(), (1, 14), "and the other way around")
      study["boss"]["minis"] = 0
      self.assertEqual(count(), (1, 0), "0 turns them off")
      study["boss"].update(size=3, minis=100)
      self.assertEqual(count(), (0, 3), "never more than a round holds")

  def test_what_an_answer_does_to_a_mini_boss(self):
    text = lambda **row: practice.boss_text(practice.STUDY, {"viewed": stamp(0), "skipped": [stamp(0)], **row})
    self.assertEqual(text(), "Mini boss: 1 right answer to beat it.")
    self.assertEqual(text(correct=right(1)), "Beaten!")
    self.assertEqual(text(correct=right(1, guess=True)), "", "a lucky guess beats nothing, but the schedule brings it back")
    self.assertEqual(text(wrong=wrong(1)), "2 more right answers to beat it.", "a miss makes it a full boss")
    self.assertEqual(text(wrong=wrong(1), correct=right(2)), "1 more right answer to beat it.")

  def test_a_right_answer_is_no_hit_while_the_boss_rests(self):
    study = practice.STUDY
    row = {"wrong": wrong(0), "correct": [{"at": stamp(1, 9)}, {"at": stamp(1, 10)}]}
    self.assertEqual(practice.boss_state(study, row)[1], 1)

  def test_streak_counts_days_in_a_row_and_spends_free_misses(self):
    data = self.deck([question(f"Q{i}") for i in range(1, 4)])
    study = {**practice.read_study(data), "streak": {"answers": 2, "misses": 1, "per": "month"}}
    answers = lambda *days: {"correct": [{"at": stamp(day, hour)} for day in days for hour in (9, 10)]}
    data["tracking"] = {"Q1": answers(0, 1, 3, 4)}
    with at(4, 12):
      current, best, today, left, week = practice.streak_info(data, study)
    self.assertEqual((current, best, today, left), (4, 4, 2, 0))
    self.assertEqual(week, "··■■○■■")
    data["tracking"] = {"Q1": answers(0, 1, 4, 5)}
    with at(5, 12):
      self.assertEqual(practice.streak_info(data, study)[:2], (2, 2), "two missed days in a row break it")
    with at(6, 12):
      self.assertEqual(practice.streak_info(data, study)[:3], (2, 2, 0), "today does not break a streak until it is over")
    self.assertIn("No streak yet", practice.streak_text(self.deck(), practice.STUDY))

  def test_ready_text_groups_by_topic(self):
    data = self.deck([question("Q1", topic="signs"), question("Q2", topic="Signs"), question("Q3")])
    data["tracking"] = {"Q1": {"correct": right(0, 1, 2)}, "Q3": {"wrong": wrong(0)}}
    text = practice.ready_text(data, practice.read_study(data))
    self.assertIn("1 of 2 ready, 0 started  Signs", text)
    self.assertIn("0 of 1 ready, 1 started  No topic", text)

  def test_history_shows_skips_and_filters(self):
    data = self.deck([question("A"), question("B"), question("C"), question("D")])
    data["tracking"] = {"A": {"viewed": stamp(0), "wrong": wrong(0)}, "B": {"viewed": stamp(0), "skipped": [stamp(1)]}, "C": {"viewed": stamp(0), "correct": [{"at": stamp(0)}]}, "D": {"viewed": stamp(2)}}
    everything, wrongs, skipped, both = (practice.history_text(data, False, kinds) for kinds in ((), {"wrong"}, {"skipped"}, {"wrong", "skipped"}))
    names = lambda text: [key for key in "ABCD" if f"Question {key}?" in text]
    self.assertEqual([names(text) for text in (everything, wrongs, skipped, both)], [list("ABCD"), ["A"], ["B", "D"], ["A", "B", "D"]])
    self.assertIn("1 of 2 right, total 1 of 2", everything, "skips don't change the score")
    self.assertIn("Skipped. ✓ Answer: Yes", skipped)

  def test_an_exam_records_and_reports_skips(self):
    data = self.deck([question(f"Q{i}") for i in range(1, 5)])
    data["study"] = {"mock": {"count": 4, "shuffleQuestions": False, "skips": None, "endRight": 0}}
    moves, got = iter(["skip", 0, 1, None]), []
    with mock.patch.object(practice, "ask", lambda *parts: next(moves)), mock.patch.object(practice, "confirm", return_value=True), mock.patch.object(practice, "results", lambda *parts: got.append(parts)): practice.test(data, "exam")
    self.assertEqual([q["id"] for q in got[0][-1]], ["Q1", "Q4"], "one skipped and one left open")
    self.assertEqual([len(data["tracking"][key].get("skipped", [])) for key in ("Q1", "Q2", "Q3", "Q4")], [1, 0, 0, 1])

  def test_history_text_lists_answers_newest_first(self):
    data = self.deck()
    data["tracking"] = {"Q1": {"wrong": wrong(0, answer="No"), "correct": right(1, guess=True)}, "Gone": {"correct": right(0)}}
    text = practice.history_text(data)
    self.assertLess(text.index("(lucky guess)"), text.index("You chose: No"))
    self.assertIn("0 of 1 right", text)
    self.assertNotIn("Gone", text)
    self.assertEqual(practice.history_text(self.deck()), "No answers yet.")


class Filters(DeckCase):
  def test_progress_and_tags_only_look_at_the_chosen_sources(self):
    source = lambda name: [{"name": name, "url": "https://example.com"}]
    bank = [question("Q1", tags=["A"], sources=source("X")), question("Q2", tags=["A"], sources=source("Y")), question("Q3", sources=source("X"))]
    ids = lambda *included, excluded=(): [q["id"] for q in practice.pool(bank, included, excluded)]
    self.assertEqual(ids(("tag", "A"), ("source", "X")), ["Q1"])
    self.assertEqual(ids(("source", "X"), ("source", "Y")), ["Q1", "Q2", "Q3"])
    self.assertEqual(ids(("tag", "A"), excluded=[("source", "X")]), ["Q2"])
    self.assertEqual([q["id"] for q in practice.in_sources(bank, {("tag", "A"), ("source", "X")}, set())], ["Q1", "Q3"])

  def questions(self):
    return [question("Q1", tags=["Signs"], sources=[{"name": "Book", "url": "https://example.com"}]), question("Q2", tags=["Signs", "AI"]), question("Q3", tags=["Rules"]), question("Q4", None)]

  def test_pool_hides_the_excluded_tags_by_default(self):
    self.assertEqual([q["id"] for q in practice.pool(self.questions())], ["Q1", "Q3", "Q4"])

  def test_pool_includes_any_chosen_tag_and_excluding_wins(self):
    ids = lambda **options: [q["id"] for q in practice.pool(self.questions(), **options)]
    self.assertEqual(ids(included={("tag", "Signs")}, excluded=set()), ["Q1", "Q2"])
    self.assertEqual(ids(included={("tag", "Signs")}, excluded={("tag", "AI")}), ["Q1"])

  def test_a_question_seen_but_not_answered_is_skipped(self):
    tracking = {"Q1": {"viewed": stamp()}, "Q2": {"viewed": stamp(), "correct": right(0)}, "Q4": {"viewed": stamp()}}
    ids = lambda name: [q["id"] for q in practice.pool(self.questions(), {("history", name)}, set(), tracking)]
    self.assertEqual(ids("Skipped"), ["Q1"], "answered and unscored questions are not skipped")
    self.assertEqual(ids("Unviewed"), ["Q3"])

  def test_answering_a_skipped_question_takes_it_out_of_skipped(self):
    skipped = ("history", "Skipped")
    row = {"viewed": stamp(0), "skipped": [stamp(0)]}
    self.assertIn(skipped, practice.filters_for(question("Q1"), {"Q1": row}))
    for answer in ({"correct": right(1)}, {"wrong": wrong(1)}):
      self.assertNotIn(skipped, practice.filters_for(question("Q1"), {"Q1": {**row, **answer}}))

  def test_resetting_skipped_makes_seen_questions_new_on_every_device(self):
    progress = lambda **extra: {"updated": 1, "tracking": {"Q1": {"viewed": stamp(0)}, "Q2": {"viewed": stamp(0), "correct": right(0)}, "Q3": {"viewed": stamp(2)}}, "filters": {"included": [], "excluded": []}, **extra}
    merged = practice.merge_progress(progress(tracking={}, resets={"skipped": [millis(1), millis(1)]}), progress())
    self.assertEqual(set(merged["tracking"]), {"Q2", "Q3"})
    self.assertEqual(merged["tracking"]["Q2"]["viewed"], stamp(0))
    again = practice.merge_progress(progress(tracking={"Q1": {"viewed": stamp(3)}}, resets={"skipped": [millis(1), millis(1)]}), progress())
    self.assertEqual(again["tracking"]["Q1"]["viewed"], stamp(3), "seeing it again counts again")

  def test_guess_finds_questions_with_a_lucky_guess(self):
    tracking = {"Q1": {"viewed": stamp(), "correct": right(0, guess=True)}, "Q2": {"viewed": stamp(), "correct": right(0)}}
    self.assertEqual([q["id"] for q in practice.pool(self.questions(), {("history", "Guess")}, set(), tracking)], ["Q1"])

  def test_progress_filters_and_tags_come_in_a_fixed_order(self):
    data, seen, progress, make = self.deck([question("Q1", overlap="Q1", tags=["AI", "Mine", "Overlapping", "Signs", "Unreliable"]), question("Q2", overlap="Q1")]), [], [], practice.button
    def button(text, value, *rest, **options):
      if not callable(text) and "Unviewed" in text or not callable(text) and "Correct" in text: self.fail("the short names are shown")
      if isinstance(value, tuple) and value[0] == "filter" and value[1] and value[1][0] != "source": (seen if value[1][0] == "tag" else progress).append(value[1][1])
      return make(text, value, *rest, **options)
    with mock.patch.object(practice, "button", button), mock.patch.object(practice, "view", lambda *parts, **options: None):
      practice.home(data)
      self.assertEqual(progress, ["Unviewed", "Skipped", "Correct", "Guess", "Wrong"])
      self.assertEqual(seen, ["Unique", "Overlapping", "AI", "Unreliable", "Mine", "Signs"])
      seen.clear()
      data["metadata"]["tag_order"] = ["Signs", "AI"]
      practice.home(data)
    self.assertEqual(seen, ["Signs", "AI", "Mine", "Overlapping", "Unique", "Unreliable"], "a deck can name its own order")

  def test_each_source_shows_how_much_of_it_was_viewed(self):
    source = lambda name: [{"name": name, "url": "https://example.com"}]
    data, seen, make = self.deck([question("Q1", sources=source("X")), question("Q2", sources=source("X")), question("Q3", sources=source("X")), question("Q4", sources=source("Y"))]), [], practice.button
    data["tracking"] = {"Q1": {"viewed": stamp(0)}, "Q2": {"viewed": stamp(0), "correct": right(0)}}
    with mock.patch.object(practice, "button", lambda text, *rest, **options: seen.append(text() if callable(text) else text) or make(text, *rest, **options)), mock.patch.object(practice, "view", lambda *parts, **options: None): practice.home(data)
    self.assertEqual([re.sub(" +", " ", text).strip() for text in seen if "%" in text and "ready" not in text], ["X 66% 3", "Y 0% 1"])

  def test_unique_keeps_one_question_from_each_overlapping_group(self):
    bank = [question("Q1", overlap="Q1", tags=["Signs"]), question("Q2", overlap="Q1", tags=["Rules"]), question("Q3"), question("Q4", overlap="Q4"), question("Q5", overlap="Q4")]
    ids = lambda included, tracking=None: [q["id"] for q in practice.pool(bank, included, set(), tracking)]
    self.assertEqual(ids({practice.UNIQUE}), ["Q1", "Q3", "Q4"])
    self.assertEqual(ids({practice.UNIQUE, ("tag", "Rules")}), ["Q2"], "other filters come first")
    self.assertEqual(ids({practice.UNIQUE}, {"Q5": {"correct": right(0)}}), ["Q1", "Q3", "Q5"], "the one already started stays")

  def test_history_filters_narrow_the_tag_filters(self):
    tracking = {"Q1": {"viewed": stamp(), "wrong": wrong(0)}, "Q2": {"viewed": stamp(), "correct": right(0)}}
    ids = lambda *included: [q["id"] for q in practice.pool(self.questions(), set(included), set(), tracking)]
    self.assertEqual(ids(("history", "Wrong")), ["Q1"])
    self.assertEqual(ids(("history", "Unviewed")), ["Q3", "Q4"])
    self.assertEqual(ids(("history", "Wrong"), ("history", "Correct")), ["Q1", "Q2"])
    self.assertEqual(ids(("history", "Correct"), ("tag", "Rules")), [])

  def test_saved_filters_come_back_and_broken_ones_fall_back_to_the_defaults(self):
    data = self.deck(self.questions())
    practice.save_filters(data, {("tag", "Signs"), ("tag", "AI")}, {("tag", "AI")})
    self.assertEqual(practice.load_filters(practice.Store()), ({("tag", "Signs")}, {("tag", "AI")}))
    self.assertGreater(data["filters_updated"], 0)
    self.assertEqual(practice.load_filters({"filters": "broken"}), (set(), set(practice.EXCLUDED)))

  def test_hand_picked_sets_work_as_sources(self):
    practice.Store({"metadata": {"sets": {"Must do": ["Q2", "Q9"]}}, "questions": self.questions()})
    self.addCleanup(practice.PICKED.clear)
    self.assertEqual([q["id"] for q in practice.pool(self.questions(), {("source", "Must do")}, set())], ["Q2"])

  def test_study_pool_ignores_history_filters_and_unscored_questions(self):
    data = self.deck(self.questions())
    practice.save_filters(data, {("history", "Wrong")}, {("tag", "AI")})
    self.assertEqual([q["id"] for q in practice.study_pool(data)], ["Q1", "Q3"])

  def test_tags(self):
    self.assertEqual(practice.read_tags(" a, b ,, a,c "), ["a", "b", "c"])
    self.assertEqual(practice.replace_tag(["a", "b", "c"], "b", "x"), ["a", "x", "c"])
    self.assertEqual(practice.replace_tag(["a", "b", "c"], "b", "a"), ["a", "c"], "merging does not repeat a tag")
    self.assertEqual(practice.replace_tag(["a", "b"], "b", None), ["a"])


class FiltersSection(DeckCase):
  """The Filters section on the home screen folds away, and the device remembers how it was left."""
  def test_it_starts_open(self):
    self.assertFalse(practice.UI_STATE.exists())
    self.assertTrue(practice.filters_open())

  def test_the_last_state_is_remembered(self):
    practice.save_ui(filters_open=False)
    self.assertFalse(practice.filters_open())
    self.assertEqual(json.loads(practice.UI_STATE.read_text(encoding="utf-8")), {"filters_open": False})
    practice.save_ui(filters_open=True)
    self.assertTrue(practice.filters_open())

  def test_other_remembered_values_are_kept(self):
    practice.save_ui(other=1)
    practice.save_ui(filters_open=False)
    self.assertEqual(practice.read_ui(), {"other": 1, "filters_open": False})

  def test_a_damaged_state_file_means_open(self):
    for text in ("", "not json", "[]", '{"filters_open": "no"}', '{"filters_open": null}'):
      practice.UI_STATE.write_text(text, encoding="utf-8")
      self.assertTrue(practice.filters_open(), text)

  def test_folding_never_touches_the_deck(self):
    self.deck()
    before = self.bank.read_bytes()
    practice.save_ui(filters_open=False)
    self.assertEqual(self.bank.read_bytes(), before)
    self.assertNotIn(practice.UI_STATE, practice.deck_files())

  def test_the_home_screen_hides_the_filters_only_when_folded(self):
    data = self.deck([question("Q1", tags=["Signs"])])
    def labels():
      seen, make = [], practice.button
      def button(text, value, *rest, **options):
        seen.append(text() if callable(text) else text)
        return make(text, value, *rest, **options)
      with mock.patch.object(practice, "button", button), mock.patch.object(practice, "view", lambda *parts, **options: None), at(0): practice.home(data)
      return seen
    opened = labels()
    self.assertTrue(any(text == "▾ Filters" for text in opened), opened)
    self.assertTrue(any("Clear selection" in text for text in opened))
    self.assertTrue(any("Signs" in text for text in opened))
    practice.save_ui(filters_open=False)
    folded = labels()
    self.assertTrue(any(text == "▸ Filters" for text in folded), folded)
    self.assertFalse(any("Clear selection" in text or "Signs" in text or "Reset wrong" in text for text in folded), folded)
    self.assertTrue(any("History" in text for text in folded), "the rest of the home screen stays")


class Quiz(DeckCase):
  def test_choice_texts_describe_picture_answers(self):
    q = question(choiceImages=[{"src": "data:image/png;base64,AAAA", "alt": "Stop sign"}, None, {"src": "data:image/png;base64,BBBB"}])
    self.assertEqual(practice.choice_texts(q), ["Stop sign", "No", "Picture 3"])

  def test_details_marks_the_choice(self):
    self.assertEqual(practice.details(question(), 0), "✓ Choice: Yes\n✓ Answer: Yes")
    self.assertEqual(practice.details(question(), 1), "✗ Choice: No\n✓ Answer: Yes")
    self.assertEqual(practice.details(question(answer=None), 1), "Choice: No\nAnswer: Not verified.")
    self.assertEqual(practice.details(question(), 1, show_key=False), "Choice: No\n")

  def test_session_lists_scored_misses_only(self):
    questions = [question("Q1"), question("Q2", 1), question("Q3", None), question("Q4")]
    self.assertEqual(practice.session(questions, [0, 2, 1, practice.SKIPPED]), [(questions[1], 2), (questions[3], practice.SKIPPED)])
    self.assertIn("Skipped", practice.review([], [questions[3]]))
    self.assertIn("Wrong: 1", practice.review(practice.session(questions, [0, 2, 1])))
    self.assertIn("No wrong answers", practice.review([]))

  def test_mix_topics_keeps_every_question_and_spreads_topics(self):
    questions = [question(f"A{i}", topic="a") for i in range(3)] + [question(f"B{i}", topic="B") for i in range(3)]
    for _ in range(20):
      mixed = practice.mix_topics(questions)
      self.assertCountEqual([q["id"] for q in mixed], [q["id"] for q in questions])
      self.assertTrue(all(one["topic"] != two["topic"] for one, two in zip(mixed, mixed[1:])))

  def test_pick_chooses_questions_for_each_mode(self):
    data = self.deck([question(f"Q{i}") for i in range(1, 8)] + [question("Unscored", None)])
    data["study"] = {"newPerDay": 2, "mock": {"count": 3, "pass": 80, "minutes": 0}}
    data["tracking"] = {"Q1": {"wrong": wrong(0)}}
    study = practice.read_study(data)
    with at(2):
      today = practice.pick(data, "today", study)
      self.assertEqual(today[0]["id"], "Q1", "reviews come before new questions")
      self.assertEqual(len(today), 3)
      self.assertEqual([q["id"] for q in practice.pick(data, "boss", study)], ["Q1"])
      self.assertEqual(len(practice.pick(data, "exam", study)), 3)
      self.assertEqual(len(practice.pick(data, "practice", study)), 8)

  def test_a_tailored_exam_follows_your_history(self):
    twin = lambda key: {**question(key), "overlap": "Same"}
    data = self.deck([question(f"Q{i}") for i in range(1, 41)] + [twin("A"), twin("B"), question("Unscored", None)])
    right = lambda *days: [{"at": stamp(day)} for day in days]
    data["study"] = {"readyDays": 2, "mock": {"count": 10, "tailor": True}}
    data["tracking"] = {**{f"Q{i}": {"wrong": wrong(0)} for i in range(1, 9)}, **{f"Q{i}": {"correct": right(0)} for i in range(9, 21)}, "Q21": {"wrong": wrong(0), "correct": right(1, 2)}, "A": {"wrong": wrong(0)}}
    study = practice.read_study(data)
    with at(3):
      for _ in range(50):
        keys = [q["id"] for q in practice.pick(data, "exam", study)]
        self.assertEqual((len(keys), len(set(keys))), (10, 10))
        weak, new = {f"Q{i}" for i in range(1, 9)} | {"A", "B"}, {f"Q{i}" for i in range(22, 41)}
        self.assertEqual((len(weak & set(keys)), len(new & set(keys))), (5, 3))
        self.assertLess(len({"A", "B"} & set(keys)), 2, "overlapping questions stand for each other")
      data["study"]["mock"]["count"] = 35
      keys = {q["id"] for q in practice.pick(data, "exam", practice.read_study(data))}
      self.assertEqual((len(weak & keys), len(new & keys)), (9, 19), "missed questions fill in first, then new ones, then ones you know")
      self.assertEqual(len(keys), 35)
      data["study"]["mock"]["count"] = 500
      self.assertEqual(len(practice.pick(data, "exam", practice.read_study(data))), 41, "overlapping questions never meet, even when the pool runs out")
      data["study"]["mock"]["tailor"] = False
      for _ in range(50): self.assertEqual(len({"A", "B"} & {q["id"] for q in practice.pick(data, "exam", practice.read_study(data))}), 1, "a random exam has one of them too")
      data["study"]["mock"]["tailor"] = True
      data["tracking"] = {}
      data["study"]["mock"]["count"] = 10
      self.assertEqual(len(practice.pick(data, "exam", practice.read_study(data))), 10, "it also works without any history")

  def test_an_exam_asks_the_same_wording_once(self):
    sign = lambda key, name: question(key, question="This sign means:", image={"src": f"data:image/png;base64,{name}", "alt": name})
    questions = [question("P1", question="Parking is NOT allowed:"), question("P2", question="Parking is not allowed"), sign("S1", "AAAA"), sign("S2", "BBBB")]
    for _ in range(30):
      keys = [q["id"] for q in practice.one_per_group(questions)]
      self.assertEqual((len(keys), keys[1:]), (3, ["S1", "S2"]), "signs with the same text but other pictures are different questions")

  def test_a_deck_brings_its_own_exam_rules(self):
    data = self.deck()
    data["metadata"]["mock"] = {"skips": None, "endWrong": 11, "back": "no", "pass": 900}
    rules = practice.read_study(data)["mock"]
    self.assertEqual((rules["skips"], rules["endWrong"], rules["back"], rules["pass"]), (None, 11, True, 80), "broken values are ignored")
    data["study"] = {"mock": {"skips": 3, "back": False}}
    rules = practice.read_study(data)["mock"]
    self.assertEqual((rules["skips"], rules["endWrong"], rules["back"]), (3, 11, False), "your settings go over the deck's")

  def test_answers_are_shuffled_sensibly(self):
    order = lambda *choices: practice.answer_order({"choices": list(choices)}, True)
    self.assertEqual({order("1", "2", "3", "4")[0] for _ in range(200)}, {0, 1, 2, 3})
    for _ in range(20):
      self.assertEqual(order("1", "All of the above", "3")[-1], 1)
      for place in ("Both A and B", "a and c", "A, B, and C.", "Neither a or b", "Both of the above may happen"): self.assertEqual(order("1", "2", "3", place), [0, 1, 2, 3], place)
    self.assertEqual(practice.answer_order({"choices": ["1", "2"]}, False), [0, 1])

  def exam(self, moves, count=5, **rules):
    """Sit an exam: r answers right, w wrong, n moves on, s skips, b goes back. Return what was shown and the result."""
    data, seen, done = self.deck([question(f"Q{i}") for i in range(count)]), [], []
    data["study"] = {"mock": {"count": count, "shuffleQuestions": False, **rules}}
    moves = iter(moves)
    def ask(s, q, show_key, told):
      seen.append((q["id"], told, show_key))
      move, right = next(moves, "end"), s.orders[q["id"]].index(q["answer"])
      return {"r": right, "w": (right + 1) % 3, "n": "next", "s": "skip", "b": "back"}.get(move, move)
    with mock.patch.object(practice, "ask", ask), mock.patch.object(practice, "confirm", return_value=True), mock.patch.object(practice, "results", lambda data, mode, study, questions, answers, reason, seconds, skipped: done.append((reason, [chosen if chosen < 0 else chosen == q["answer"] for q, chosen in zip(questions, answers)]))): practice.test(data, "exam")
    return data, seen, done[0] if done else None

  def test_exam_ends_at_enough_right_or_wrong_answers(self):
    self.assertEqual(self.exam("rwr", endRight=2)[2], ("", [True, False, True]))
    self.assertEqual(self.exam("wrw", endWrong=2, shuffleAnswers=True)[2], ("", [False, True, False]))
    self.assertEqual(self.exam("rrrrr")[2], ("", [True] * 5))
    _, seen, done = self.exam("rnwnrn", endRight=2, result=True)
    self.assertEqual((len(seen), done), (6, ("", [True, False, True])), "the last answer is still marked before the exam ends")

  def test_ending_an_exam_asks_first(self):
    data, moves, got = self.deck([question("Q1")]), iter(["end", 0, "next"]), []
    with mock.patch.object(practice, "ask", lambda *parts: next(moves)), mock.patch.object(practice, "confirm", return_value=None) as asked, mock.patch.object(practice, "results", lambda *parts: got.append(parts)): practice.test(data, "exam")
    self.assertEqual((asked.call_count, got[0][4]), (1, [0]), "cancel goes back to the exam")

  def test_saving_over_another_file_asks_first(self):
    data, other = self.deck(), self.folder / "other.json"
    other.write_text("mine", encoding="utf-8")
    actions = iter(["sync", None])
    practice.save_ui(sync="File")
    with mock.patch.object(practice, "keyring_value", return_value=""), mock.patch.object(practice.sys.stdin, "isatty", return_value=True), mock.patch.object(practice, "home", lambda *parts, **options: next(actions)), mock.patch.object(practice, "path_dialog", return_value=other), mock.patch.object(practice, "confirm", return_value=None): practice.main()
    self.assertEqual(other.read_text(encoding="utf-8"), "mine")

  def test_loading_a_copy_adds_or_replaces_progress(self):
    row, other = lambda day: {"viewed": f"2026-12-0{day}T00:00:00Z", "correct": [{"at": f"2026-12-0{day}T00:00:00Z"}]}, self.folder / "other.json"
    questions = [question("Q1"), question("Q2")]
    for how, method, kept in (("add", "off", ["Q1", "Q2"]), ("replace", "off", ["Q2"]), ("replace", "code", ["Q1", "Q2"]), (None, "off", ["Q1"])):
      practice.write_database(other, practice.Store({"metadata": {}, "questions": questions, "tracking": {"Q2": row(2)}}))
      self.deck(questions, tracking={"Q1": row(1)}, resets={"correct": [5, practice.read_time("2026-12-03T00:00:00Z")]})
      practice.save_sync(method=method)
      with mock.patch.object(practice, "path_dialog", return_value=other), mock.patch.object(practice, "view", return_value=how): practice.load_copy()
      with self.subTest(how=how, method=method):
        self.assertEqual(sorted(practice.Store()["tracking"]), kept)
        if how: self.assertTrue(practice.Store()["tracking"]["Q2"]["correct"], "a reset does not drop what you load")

  def test_a_file_that_cannot_be_opened_says_why(self):
    path = self.folder / "other.json"
    with self.assertRaisesRegex(ValueError, "no file other.json"): practice.read_deck(path)
    for text, why in (("nope", "not a deck file"), ("[1]", "Invalid deck"), (json.dumps({"questions": [question("Q1"), question("Q1")]}), "must be unique")):
      path.write_text(text, encoding="utf-8")
      with self.assertRaisesRegex(ValueError, "other.json.*" + why): practice.read_deck(path)

  def test_exam_tells_only_what_the_rules_allow(self):
    self.assertEqual([row[1:] for row in self.exam("wr")[1][:2]], [(False, False)] * 2)
    self.assertEqual([row[1:] for row in self.exam("wnrn", result=True)[1][:4]], [(False, False), (True, False)] * 2)
    self.assertEqual([row[1:] for row in self.exam("wnrn", result=True, key=True)[1][:4]], [(False, False), (True, True), (False, False), (True, False)])

  def test_the_exam_screen_offers_only_what_the_rules_allow(self):
    data = self.deck([question("Q0"), question("Q1")])
    def shown(**rules):
      data["study"], found = {"mock": {"count": 2, "back": False, **rules}}, []
      def view(title, body, actions=(), keys=None, **options): found.append(keys)
      with mock.patch.object(practice, "view", view), mock.patch.object(practice, "confirm", return_value=True), mock.patch.object(practice, "results", lambda *parts: None): practice.test(data, "exam")
      return found[0]
    self.assertFalse({"left", "7", "8", "9"} & set(shown()), "no going back, skipping or hints")
    keys = shown(back=True, skips=None, shuffleAnswers=True)
    self.assertEqual((keys["left"], keys["7"]), ("back", "skip"))

  def test_skipped_questions_come_back_or_count_as_wrong(self):
    data, seen, done = self.exam("sr" + "rrrr", skips=None)
    self.assertEqual([row[0] for row in seen], ["Q0", "Q1", "Q2", "Q3", "Q4", "Q0"])
    self.assertEqual(done, ("", [True] * 5))
    self.assertFalse(any(row.get("wrong") for row in data["tracking"].values()))
    self.assertEqual(self.exam("ssrr", skips=None, skipWrong=True, endWrong=2)[2], ("", [practice.SKIPPED] * 2))

  def test_manual_pages_link_to_the_right_page(self):
    data = self.deck()
    q = question(validation={"pages": [212, 12.5]})
    self.assertEqual(practice.manual_pages(data, q), [], "no manual, no links")
    data["metadata"]["manual"] = {"url": "https://example.com/manual.pdf", "page_offset": 2, "local": "file:///Z:/missing/manual.pdf"}
    self.assertEqual(practice.manual_pages(data, q), [("212", "https://example.com/manual.pdf#page=214&navpanes=0&view=FitH"), ("12.5", "https://example.com/manual.pdf#page=14.5&navpanes=0&view=FitH")])
    data["metadata"]["manual"] = {"url": "http://example.com/manual.pdf"}
    self.assertEqual(practice.manual_pages(data, q), [], "only https manuals are linked")

  def test_places_set_in_the_editor_replace_the_pages(self):
    data, q = self.deck([question("Q1")]), question("Q1")
    data["metadata"]["manual"] = {"url": "https://example.com/manual.pdf"}
    q["validation"].update(pages=[5], pointers=[{"page": 7, "text": "stop"}, {"page": 7}, {"url": "https://example.org/a#b"}])
    practice.validate(q)
    self.assertEqual(practice.manual_pages(data, q), [("7", "https://example.com/manual.pdf#page=7&navpanes=0&view=FitH:~:text=stop"), ("7", "https://example.com/manual.pdf#page=7&navpanes=0&view=FitH"), ("example.org", "https://example.org/a#b")])
    q["validation"]["pointers"] = []
    self.assertEqual(practice.manual_pages(data, q), [], "a question can have no places at all")
    q["validation"]["pointers"] = [{"url": "http://example.org"}]
    with self.assertRaises(ValueError): practice.validate(q)

  def test_explanation_gathers_the_note_quote_and_links(self):
    data = self.deck()
    data["metadata"]["manual"] = {"url": "https://example.com/m.pdf"}
    q = question(note="Because.", validation={"pages": [7], "quote": {"page": 7, "text": "Stop."}, "references": [{"url": "https://example.com/law"}, {"url": "ftp://example.com/x"}]})
    self.assertEqual(practice.explanation(data, q), ["Because.", "“Stop.” (manual page 7)", "Manual page 7: https://example.com/m.pdf#page=7", "https://example.com/law"])


class Forms(DeckCase):
  """Forms never drop what you typed without asking."""
  def play(self, run, *steps):
    """Each step gets the form's fields and returns the button that was pressed."""
    steps, asked = iter(steps), []
    def form(title, fields, *rest, **options):
      fields.update(practice.as_fields(fields))
      return next(steps)(fields)
    with mock.patch.object(practice, "form", form), mock.patch.object(practice, "confirm", lambda *parts: asked.append(parts) or len(asked) > 1): run()
    return len(asked)

  def test_the_editor_asks_before_it_drops_changes(self):
    self.deck()
    change = lambda fields: setattr(fields["question"], "text", "Changed?")
    kept = lambda fields: self.assertEqual(fields["question"].text, "Changed?")
    self.assertEqual(self.play(practice.edit_bank, lambda fields: None), 0, "nothing to lose")
    self.assertEqual(self.play(practice.edit_bank, change, kept), 2, "cancel keeps the text, then leave")
    self.assertEqual(self.play(practice.edit_bank, lambda fields: change(fields) or "save", lambda fields: None), 0, "saved")
    self.assertEqual(self.saved()["questions"][0]["question"], "Changed?")

  def test_the_editor_marks_only_real_changes_and_a_new_id_keeps_its_place(self):
    self.deck()
    first, second = (q["id"] for q in self.saved()["questions"][:2])
    before = self.bank.read_bytes()
    self.play(practice.edit_bank, lambda fields: "save", lambda fields: None)
    self.assertEqual(self.bank.read_bytes(), before, "nothing changed, so nothing to sync")
    self.play(practice.edit_bank, lambda fields: setattr(fields["id"], "text", "NEW1") or "save", lambda fields: None)
    self.assertEqual([q["id"] for q in self.saved()["questions"][:2]], ["NEW1", second])
    self.assertEqual(set(practice.edited(self.saved()["metadata"])), {first, "NEW1"})
    self.play(lambda: practice.edit_bank(True), lambda fields: "new", lambda fields: setattr(fields["name"], "text", "a, b") or "save", lambda fields: None, lambda fields: None)
    self.assertNotIn("a, b", self.saved()["metadata"]["tag_definitions"], "a comma separates tags")

  def test_the_options_ask_before_they_drop_changes(self):
    data, name = self.deck(), "new questions a day"
    run = lambda: practice.options_form(data)
    self.assertEqual(self.play(run, lambda fields: None), 0)
    self.assertEqual(self.play(run, lambda fields: setattr(fields[name], "text", "7"), lambda fields: self.assertEqual(fields[name].text, "7")), 2)
    self.assertEqual(self.play(run, lambda fields: "feedback", lambda fields: ("tab", "Sync"), lambda fields: None), 2, "a switched button counts, and so does changing tabs")
    self.assertEqual(self.play(run, lambda fields: setattr(fields[name], "text", "7") or "save"), 0)
    self.assertEqual(practice.read_study(data)["newPerDay"], 7)

  def test_each_sync_choice_counts_at_once(self):
    self.deck()
    steps = iter([("method", "code"), ("method", "nostr"), ("method", "off"), ("tab", "Study")])
    seen = []
    with mock.patch.object(practice, "view", lambda *parts, **options: seen.append(practice.sync_settings()["method"]) or next(steps)): self.assertEqual(practice.settings(), "Study")
    self.assertEqual(seen, ["off", "code", "nostr", "off"])

  def test_an_empty_value_shows_as_empty(self): self.assertEqual((practice.text_field(None).text, practice.text_field(0).text), ("", "0"))


class Words(unittest.TestCase):
  def test_plural(self):
    self.assertEqual(practice.plural(1, "question"), "1 question")
    self.assertEqual(practice.plural(0, "question"), "0 questions")

  def test_bar(self):
    self.assertEqual(practice.bar(1, 4, 8), "██░░░░░░")
    self.assertEqual(practice.bar(0, 0, 4), "░░░░")
    self.assertEqual(practice.bar(4, 4, 4), "████")

  def test_passed(self):
    self.assertTrue(practice.passed({"right": 40, "total": 50, "pass": 80}))
    self.assertFalse(practice.passed({"right": 39, "total": 50, "pass": 80}))

  def test_deck_name_is_safe_as_a_file_name(self):
    self.assertEqual(practice.deck_name('  My: deck/2?. '), "My deck2")
    self.assertEqual(practice.deck_name("con"), "")
    self.assertEqual(practice.deck_name("LPT1.old"), "")
    self.assertEqual(practice.deck_name(None), "")
    self.assertEqual(len(practice.deck_name("x" * 200)), 80)

  def test_typed_path_drops_quotes(self):
    self.assertEqual(practice.typed_path(' "C:/a b/c.png" '), Path("C:/a b/c.png"))


class Decks(DeckCase):
  def test_a_renamed_deck_keeps_its_file_and_a_deleted_one_is_remembered(self):
    self.deck()
    self.pick("new", "Cars: 1/2")
    self.assertEqual((practice.BANK.name, practice.deck_title()), ("Cars 12.json", "Cars: 1/2"))
    self.pick(("rename", 0), "Trucks")
    self.assertEqual((practice.BANK.name, practice.deck_title(), practice.Store()["metadata"]["title"]), ("Cars 12.json", "Trucks", "Trucks"))
    self.assertEqual(practice.read_ui()["open"], "Cars 12.json", "the next start opens it again")
    with self.assertRaises(ValueError): practice.delete_deck(practice.BANK)
    path, identity = practice.BANK, practice.deck_files()[practice.BANK]
    practice.BANK = self.bank
    with mock.patch.object(practice, "view", return_value=None): practice.delete_deck(path)
    self.assertTrue(path.exists(), "cancel keeps the deck")
    with mock.patch.object(practice, "view", return_value=True): practice.delete_deck(path)
    self.assertFalse(path.exists())
    self.assertTrue(practice.known_decks()[identity]["deleted"])

  def pick(self, action, name=""):
    """Press a button in Decks, with a name typed in."""
    with mock.patch.object(practice, "view", return_value=action), mock.patch.object(practice, "text_field", lambda *parts: mock.Mock(text=name)), mock.patch.object(practice, "confirm", return_value=True): return practice.open_deck()

  def test_the_built_in_deck_can_be_deleted_and_restored(self):
    if not (HERE / "index.html").is_file(): self.skipTest("index.html is not beside this file")
    self.deck()
    self.pick("new", "Cars")
    self.pick(("delete", 1))
    self.assertFalse(self.bank.exists())
    (self.folder / "index.html").write_bytes((HERE / "index.html").read_bytes())
    self.pick("restore")
    self.assertEqual(len(self.saved()["questions"]), len(shipped_deck().questions))
    self.assertNotIn("", practice.known_decks(), "the demo stays on this computer")

  def test_replacing_a_link_keeps_pages_and_highlights(self):
    manual, other = "https://a.example/m.pdf", "https://a.example/o.pdf"
    place = lambda *pointers: {"validation": {"status": "ok", "pointers": list(pointers)}}
    data = self.deck([{**question("Q1"), **place({"page": 3})}, {**question("Q2"), **place({"url": other + "#page=7", "text": "stop"}, {"url": "https://b.example/"})}], )
    data.change({}, manual={"url": manual, "page_offset": 2})
    self.assertEqual(practice.used_links(data), {manual: 1, other: 1, "https://b.example/": 1})
    for link, new in ((other, "http://x.example/a.pdf"), (other, "https://c.example/page"), (manual, "https://c.example/page"), (other, r"C:\nowhere\a.pdf")):
      with self.assertRaises(ValueError): practice.replace_link(data, link, new)
    practice.replace_link(data, other, "https://c.example/n.pdf")
    self.assertEqual(data.questions[1]["validation"]["pointers"], [{"url": "https://c.example/n.pdf#page=7", "text": "stop"}, {"url": "https://b.example/"}])
    self.assertEqual(set(practice.edited(data["metadata"])), {"Q2"})
    practice.replace_link(data, manual, "https://c.example/m.pdf")
    self.assertEqual((data["metadata"]["manual"]["url"], data["metadata"]["manual"]["page_offset"], data.questions[0]["validation"]["pointers"]), ("https://c.example/m.pdf", 2, [{"page": 3}]))
    practice.replace_link(data, "https://c.example/n.pdf", "https://c.example/m.pdf")
    self.assertEqual(data.questions[1]["validation"]["pointers"][0], {"page": 7, "text": "stop"}, "now a page of the manual")
    self.assertEqual(practice.readable_link(practice.stored_link(r'"C:\my files\a#1.pdf"')), r"C:\my files\a#1.pdf")

  def test_deck_files_lists_decks_and_skips_other_json(self):
    self.deck()
    practice.write_database(self.folder / "Other.json", {"metadata": {"deck": "ab" * 16}, "questions": [], **deepcopy(practice.DEFAULT_PROGRESS)})
    (self.folder / "notes.json").write_text("[1, 2]", encoding="utf-8")
    (self.folder / "broken.json").write_text("{", encoding="utf-8")
    self.assertEqual({path.name: deck for path, deck in practice.deck_files().items()}, {"db.json": "", "Other.json": "ab" * 16})


class MemoryLine:
  """Stands in for the connection to the relays. Everyone who shares `stored` shares the relay."""
  def __init__(self, stored): self.stored, self.heard, self.traffic, self.sockets, self.spare = stored, [], [], [1], False
  def all(self): return True
  def get(self, owner, heal=False, **wanted):
    self.traffic.append(json.dumps(wanted))
    fits = lambda event: event["pubkey"] == owner.pubkey and event["created_at"] >= wanted.get("since", 0) and all(any([key, value] == tag[:2] for tag in event["tags"] for value in wanted[key]) for key in "dt" if key in wanted)
    return {label: event for (author, label), event in self.stored.items() if fits(event)}, True
  def send(self, event):
    self.traffic.append(json.dumps(event))
    if event["kind"] == 5:
      gone = {tag[1] for tag in event["tags"] if tag[0] == "e"}
      for key in [key for key, old in self.stored.items() if old["id"] in gone]: del self.stored[key]
      return
    key = event["pubkey"], event["tags"][0][1]
    if key in self.stored and self.stored[key]["created_at"] >= event["created_at"]: raise ValueError("The relay refused: replaced: have newer event")
    self.stored[key] = event
  def send_all(self, events):
    results = []
    for event in events:
      try: results.append(self.send(event) or True)
      except ValueError as error: results.append(str(error))
    return results


class Syncing(unittest.TestCase):
  """Several terminals, each with a folder of its own, that share a relay in memory."""
  def setUp(self):
    try: import nostr_sdk
    except ImportError: self.skipTest("nostr-sdk is not installed")
    self.stored, self.lines = {}, []

  def device(self, questions=None, demo=False, deck=None):
    folder = tempfile.TemporaryDirectory()
    self.addCleanup(folder.cleanup)
    path = Path(folder.name) / "practice.py"
    path.write_bytes(Path(practice.__file__).read_bytes())
    spec = importlib.util.spec_from_file_location("device" + str(len(self.lines)), path)
    app = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(app)
    def value(name, new=None, remove=False):
      old = app.KEYS.get(name, "")
      if new is not None or remove: app.KEYS[name] = new or ""
      return new if new is not None else old
    app.keyring_value, line = value, MemoryLine(self.stored)
    app.open_line = lambda relay=None, own=False: nullcontext(line)
    app.write_deck(app.BANK, {"metadata": {"title": "Mine", **({"demo": True} if demo else {}), **({"deck": deck} if deck else {})}, "questions": questions or [question("Q1"), question("Q2", 1), question("Q3")]})
    self.lines.append(line)
    app.save_sync(method="code")
    return app

  def answer(self, app, key, day=0):
    data = app.Store()
    data["tracking"].setdefault(key, {"viewed": stamp(day)}).setdefault("correct", []).append({"at": stamp(day)})
    data.change(progress=True)
  def state(self, app): return {key: text for key, text in app.own_rows(app.read_memory()).items() if '"device"' not in key}
  def join(self, *apps):
    key = practice.key_text("sync", "ab" * 32)
    for app in apps: app.join_device(key)
    for _ in range(2):
      for app in apps: app.sync_now()
    for app in apps[1:]: self.assertEqual(self.state(app), self.state(apps[0]))

  def test_devices_end_up_the_same_whatever_each_changed(self):
    first, second, third = self.device(), self.device(), self.device(demo=True)
    self.answer(first, "Q1")
    self.answer(second, "Q1", 1)
    self.answer(second, "Q2")
    data = second.Store()
    data.change({("question", "Q3"): {**data.questions[2], "question": "Edited?"}, ("tag", "New"): "x"})
    self.join(first, second, third)
    self.assertEqual([len(first.Store()["tracking"][key]["correct"]) for key in ("Q1", "Q2")], [2, 1])
    self.assertEqual({q["id"]: q["question"] for q in first.Store().questions}["Q3"], "Edited?")
    self.assertEqual([path.name for path, identity in third.deck_files().items() if identity], ["Mine.json"], "beside the demo, which stays")
    self.assertEqual(third.sync_now(), "Synced. Nothing new.")
    first.rename_deck(first.BANK, "Cars")
    first.sync_now(), second.sync_now()
    self.assertEqual(second.deck_title(), "Cars")
    path = next(path for path, identity in third.deck_files().items() if identity)
    with mock.patch.object(third, "view", return_value=True): third.delete_deck(path)
    for app in (third, first, second): app.sync_now()
    self.assertEqual(first.Store().questions, [], "a deleted deck goes everywhere, and an empty one takes its place")

  def test_a_relay_never_sees_personal_text_and_junk_from_it_changes_nothing(self):
    first, second = self.device([{**question("Q1"), "note": "SECRET note", "tags": ["SECRET tag"], "image": {"src": "data:image/png;base64,SECRETSECRET", "alt": "SECRET"}}, question("Q2")]), self.device(demo=True)
    data = first.Store()
    data["tracking"]["Q1"] = {"viewed": stamp(), "wrong": [{"at": stamp(), "answer": "SECRET answer"}]}
    data.change(progress=True)
    self.join(first, second)
    traffic, key = "".join(text for line in self.lines for text in line.traffic), first.keyring_value("key")
    for secret in ("SECRET", "Mine", "tracking", "Terminal", "practice", key, practice.key_text("sync", key)): self.assertNotIn(secret, traffic)
    before = self.state(first)
    for label, event in list(self.stored.items()): self.stored[label] = {**event, "content": "x", "id": "f" * 64, "created_at": event["created_at"] + 5}
    first.sync_now()
    self.assertEqual(self.state(first), before)
    self.assertNotIn("x", {event["content"] for event in self.stored.values()}, "damage is replaced")

  def test_a_code_adds_a_device_once(self):
    first, second, third = self.device(), self.device(demo=True), self.device(demo=True)
    shown, stop = [], practice.threading.Event()
    def view(title, body, *rest, waiting=None, **options):
      shown.append(body[1].text)
      return waiting(stop)
    with mock.patch.object(first, "view", view):
      showing = practice.threading.Thread(target=lambda: shown.append(first.add_device()))
      showing.start()
      while not self.stored: time.sleep(.01)
      self.assertTrue(second.join_device(shown[0].lower().replace("0", "o").replace("1", "l")).startswith("Synced"))
      showing.join(20)
    self.assertEqual(shown[1], "Device added. Everything now syncs by itself.")
    self.assertEqual(self.state(first), self.state(second))
    for wrong, words in ((shown[0], "used"), ("hello", "16 letters"), ("nsec1" + "q" * 58, "account key"), ("sync1" + "q" * 58, "mistake")):
      with self.assertRaisesRegex(ValueError, words): third.join_device(wrong)

  def test_an_account_a_new_key_and_a_removed_device(self):
    first, second = self.device(), self.device(demo=True)
    for app in (first, second): app.save_sync(method="nostr")
    secret = practice.key_text("nsec", "cd" * 32)
    for app in (first, second): app.sign_in(secret)
    self.assertEqual((second.keyring_value("key"), second.keyring_value("nostr")), (first.keyring_value("key"), ""), "the account's own key isn't kept")
    first.change_key(secret)
    with self.assertRaisesRegex(ValueError, "changed on another device"): second.sync_now()
    self.assertEqual(second.keyring_value("key"), "")
    second.sign_in(secret)
    self.assertEqual(self.state(first), self.state(second))
    memory = first.read_memory()
    other = second.read_memory()["device"]
    memory["devices"][other] = {"name": "x", "at": first.clock(), "out": True}
    first.keep_memory(memory)
    first.sync_now()
    with self.assertRaisesRegex(ValueError, "removed"): second.sync_now()

  def test_a_linked_file_holds_every_deck(self):
    first, second = self.device(), self.device(demo=True)
    path = Path(tempfile.mkdtemp()) / "all.json"
    self.addCleanup(practice.shutil.rmtree, path.parent)
    first.write_deck(first.new_file("Cars"), {"metadata": {"title": "Cars", "deck": "ab" * 16}, "questions": [question("C1")]})
    path.write_text("")
    self.answer(first, "Q1")
    for app in (first, second, first): app.fold_file(path)
    self.assertEqual(self.state(first), self.state(second))
    file, written = json.loads(path.read_text(encoding="utf-8")), path.stat().st_mtime_ns
    self.assertEqual((file["metadata"]["title"], [deck["metadata"]["title"] for deck in file["decks"]], len(file["deck_list"])), ("Mine", ["Cars"], 2))
    for app in (first, second): app.fold_file(path)
    self.assertEqual(path.stat().st_mtime_ns, written, "nothing is written without a reason")
    path.write_text(json.dumps({**file, "settings": {"practice-relay": "x"}}))
    self.answer(second, "Q2") if second.deck_files().get(second.BANK) else None
    first.answer = None
    self.answer(first, "Q3")
    first.fold_file(path)
    self.assertEqual(json.loads(path.read_text(encoding="utf-8"))["settings"], {"practice-relay": "x"}, "the web app's settings stay")

  def test_loading_a_file_adds_or_replaces_in_every_deck(self):
    first, second = self.device(), self.device()
    self.answer(first, "Q1")
    first.write_deck(first.new_file("Cars"), {"metadata": {"title": "Cars", "deck": "ab" * 16}, "questions": [question("C1")]})
    path = first.files_folder() / "practice-copy.json"
    path.write_text(first.to_json(first.everything()))
    self.answer(second, "Q2")
    self.assertEqual(second.load_file(path), "Loaded. Its progress was added to yours. New: Cars.")
    self.assertEqual(set(second.Store()["tracking"]), {"Q1", "Q2"})
    second.load_file(path, True)
    self.assertEqual(set(second.Store()["tracking"]), {"Q1"})
    path.write_text("[1]")
    with self.assertRaisesRegex(ValueError, "not a deck file"): second.load_file(path)


@lru_cache
def shipped_deck():
  """The deck inside index.html, opened once for all the tests that only read it."""
  Files.setUpClass()
  return practice.Store(Files().unpacked("data"))


class Files(unittest.TestCase):
  """Checks the files that ship with practice.py. Each is skipped when its file is not beside this one."""
  @classmethod
  def setUpClass(cls):
    cls.page = (HERE / "index.html").read_text(encoding="utf-8") if (HERE / "index.html").is_file() else None
    cls.source = Path(practice.__file__).read_text(encoding="utf-8")

  def embedded(self):
    if self.page is None: self.skipTest("index.html is not beside this file")
    return self.unpacked("data")

  def shipped(self):
    self.embedded()
    return shipped_deck()

  def unpacked(self, key):
    """The page carries its questions compressed."""
    return json.loads(zlib.decompress(base64.b64decode(re.search(rf'<script id="{key}" type="text/plain">(.*?)</script>', self.page, re.S)[1]), -15))

  def test_the_web_app_is_served_as_index_html(self):
    self.assertIn('/index.html"', self.source)
    self.assertNotIn("practice.html", self.source)
    self.assertFalse((HERE / "practice.html").exists(), "practice.html was renamed to index.html")

  def test_the_embedded_deck_is_valid(self):
    self.assertTrue(self.shipped().questions)

  def test_the_scripts_of_the_web_app_can_be_read(self):
    """One wrong name or bracket and the page can't start. Node.js finds those without a browser."""
    self.embedded()
    if not (node := shutil.which("node")): self.skipTest("Node.js is not installed")
    scripts = [text for kind, text in re.findall(r"<script([^>]*)>(.*?)</script>", self.page, re.S) if 'id="data"' not in kind and 'id="passages"' not in kind]
    self.assertGreaterEqual(len(scripts), 3)
    for text in scripts:
      result = subprocess.run([node, "--check", "-"], input=text, capture_output=True, encoding="utf-8")
      self.assertEqual(result.returncode, 0, result.stderr[:500])

  def test_the_web_app_holds_nobodys_progress(self):
    raw = self.embedded()
    self.assertFalse([key for key in raw["tracking"] if not key.startswith("DEMO")] or raw.get("exams") or raw.get("study"), "only the demo's sample answers")
    self.assertNotIn("manual", raw["metadata"])

  def test_db_json_has_the_same_questions_as_the_web_app(self):
    if not (HERE / "db.json").is_file(): self.skipTest("db.json is not beside this file")
    page, bank = self.shipped(), practice.Store(json.loads((HERE / "db.json").read_text(encoding="utf-8-sig")))
    metadata = dict(bank["metadata"])
    edits, mine = metadata.pop("sync_edits", {}), {q["id"]: q for q in bank.questions}  # Your own edits may differ. Everything else must match.
    for q in page.questions:
      if q["id"] not in edits.get("questions", {}): self.assertEqual(mine.get(q["id"]), q)
    if "manual" in metadata: metadata["manual"] = {key: value for key, value in metadata["manual"].items() if key != "local"}
    if metadata.get("manual", {}).get("edited"): metadata["manual"] = page["metadata"]["manual"]
    if not edits.get("tags"): self.assertEqual(metadata, {key: value for key, value in page["metadata"].items() if key != "sync_edits"})

  def test_the_web_app_has_a_folding_filters_section_that_starts_open(self):
    self.embedded()
    self.assertTrue(re.search(r'<button id="filterToggle"[^>]*aria-expanded="true"[^>]*aria-controls="filterBody"', self.page), "the Filters heading is a button that starts expanded")
    self.assertTrue(re.search(r'<div id="filterBody">\s*<div id="reset">.*?</div>\s*<div id="filterLegend".*?</div>\s*<div id="tagOptions"', self.page), "the reset buttons and the filters fold together")
    self.assertIn("remember(filtersKey", self.page)
    self.assertIn("recall(filtersKey)", self.page)

  def test_the_page_shows_itself_without_relying_on_a_css_rule(self):
    """WebKit never noticed when a rule such as main:has(:empty) stopped matching, so the whole app stayed blank there."""
    self.embedded()
    self.assertIn("<main hidden>", self.page)
    self.assertIn("document.querySelector('main').hidden = false", self.page)
    self.assertNotRegex(self.page, r":has\([^)]*:empty")

  def test_the_manual_opens_in_a_panel_that_resizes_and_closes(self):
    self.embedded()
    self.assertRegex(self.page, r'<meta http-equiv="Content-Security-Policy" content="[^"]*frame-src \'self\' file: https:;')
    self.assertRegex(self.page, r'<aside id="manual"[^>]* hidden><div id="manualGrip" role="separator" tabindex="0"')
    self.assertIn('onclick="closeManual()"', self.page)
    self.assertIn("remember(manualKey", self.page)
    self.assertIn('"/manual.pdf"', self.source)
    self.assertTrue("img-src data: blob: https:;" in self.page, "questions can show pictures from the web")

  def test_overlapping_questions_are_tagged_and_come_in_groups(self):
    groups = {}
    for q in self.shipped().questions:
      self.assertEqual("overlap" in q, "Overlapping" in q["tags"], q["id"])
      if "overlap" in q: groups.setdefault(q["overlap"], []).append(q["id"])
    for key, ids in groups.items(): self.assertTrue(key in ids and len(ids) > 1, key)


class WebApp(unittest.TestCase):
  """Opens index.html in a real browser, with storage that can be made to fail the way damaged storage does in Firefox."""
  ANSWER = "() => { tracking[bank[0].id] = {viewed:'2026-12-01T00:00:00Z',correct:[{at:'2026-12-01T00:00:00Z'}]}; save() }"
  BREAK = "name => { for (const action of ['getItem','setItem','removeItem']) Storage.prototype[action] = () => { throw new DOMException('',name) } }"

  def setUp(self):
    if not (HERE / "index.html").is_file(): self.skipTest("index.html is not beside this file")
    try: from playwright.sync_api import Error, sync_playwright
    except ImportError: self.skipTest("Playwright is not installed")
    tool = sync_playwright().start()
    self.addCleanup(tool.stop)
    for channel in (None, "chrome", "msedge"):
      try: browser = tool.chromium.launch(channel=channel)
      except Error: continue
      self.context, self.asked = browser.new_context(), []
      self.context.set_default_timeout(10000)
      self.page = self.starter(self.open())
      return
    self.skipTest("No Chrome, Edge or Chromium found")

  def open(self):
    page = self.context.new_page()
    page.on("dialog", lambda dialog: (self.asked.append(dialog.message), dialog.accept()))
    page.goto((HERE / "index.html").as_uri())
    self.ready(page)
    return page

  DECK = "ab"*16
  def starter(self, page):
    """A real deck of its own, with the demo's questions but without its sample progress."""
    self.go("createDeck('Practice Test',{metadata:{deck:'" + self.DECK + "',tag_definitions:builtIn.metadata.tag_definitions},questions:bank,tracking:{}})", page)
    return page

  def ready(self, page): page.wait_for_function("() => document.querySelector('#deckSelect')?.options.length")
  def answers(self, page=None): return (page or self.page).evaluate("() => Object.values(tracking).filter(row => row.correct).length")
  def notice(self): return self.page.evaluate("() => $('notice').hidden ? '' : $('notice').textContent")
  def reset(self):
    with self.page.expect_navigation(): self.page.evaluate("() => { resetApp() }")
    self.ready(self.page)
  def load(self, mode, wait=True):
    row = {"viewed": "2026-12-02T00:00:00Z", "correct": [{"at": "2026-12-02T00:00:00Z"}]}
    file = self.page.evaluate("row => JSON.stringify({metadata:{},questions:[bank[1]],tracking:{[bank[1].id]:row}})", row)
    return self.load_text(file, mode, wait)
  def load_text(self, text, mode="add", wait=True):
    self.page.evaluate("() => { $('notice').hidden = true }")
    self.page.set_input_files("#import", {"name": "db.json", "mimeType": "application/json", "buffer": text.encode()})
    if not wait: return
    self.page.wait_for_function("() => dialog.open || !$('notice').hidden")
    if self.page.evaluate("dialog.open"): self.page.click(f"[data-how={mode}]")
    self.page.wait_for_function("() => !$('notice').hidden")
    return self.notice()
  def go(self, script, page=None):
    """Run something that opens another deck, which loads the page again."""
    page = page or self.page
    with page.expect_navigation(): page.evaluate("() => { setTimeout(() => { " + script + " }) }")
    self.ready(page)

  def test_reset_erases_everything_even_during_a_quiz_or_with_a_second_tab(self):
    other = self.open()
    self.page.evaluate(self.ANSWER)
    self.page.evaluate("() => start('exam')")
    self.reset()
    self.ready(other)
    other.evaluate("() => save()")
    self.page.reload()
    self.ready(self.page)
    self.assertEqual((self.answers(), self.answers(other)), (0, 0))

  def relay(self):
    """A relay in memory. Return what it holds and heard, and a function that opens one more device."""
    relay = SimpleNamespace(stored={}, heard=[], subscriptions=[], refuse=None)
    def fits(event, wanted): return event["pubkey"] in wanted.get("authors", []) and event["created_at"] >= wanted.get("since", 0) and all(any([key[1], name] in [tag[:2] for tag in event["tags"]] for name in wanted[key]) for key in wanted if key[0] == "#")
    def connect(socket):
      def message(text):
        relay.heard.append(text)
        kind, *rest = json.loads(text)
        if kind == "EVENT":
          event = rest[0]
          reply = lambda ok, why="": socket.send(json.dumps(["OK", event["id"], ok, why]))
          if relay.refuse: return reply(False, relay.refuse)
          if event["kind"] == 5: relay.stored = {key: old for key, old in relay.stored.items() if ["e", old["id"]] not in event["tags"]}
          else:
            key = event["pubkey"], event["tags"][0][1]
            if key in relay.stored and relay.stored[key]["created_at"] >= event["created_at"]: return reply(False, "replaced: have newer event")
            relay.stored[key] = event
            for other, name, wanted in relay.subscriptions:
              if fits(event, wanted): other.send(json.dumps(["EVENT", name, event]))
          reply(True)
        elif kind == "REQ":
          name, wanted = rest
          if "until" not in wanted:
            for event in relay.stored.values():
              if fits(event, wanted): socket.send(json.dumps(["EVENT", name, event]))
          relay.subscriptions.append((socket, name, wanted))
          socket.send(json.dumps(["EOSE", name]))
        elif kind == "CLOSE": relay.subscriptions = [row for row in relay.subscriptions if row[1] != rest[0] or row[0] is not socket]
      socket.on_message(message)
    def device(script="", deck=True):
      context = self.page.context.browser.new_context()
      context.route_web_socket(re.compile("^wss:"), connect)
      if script: context.add_init_script(script)
      page = context.new_page()
      page.on("dialog", lambda dialog: dialog.accept())
      page.goto((HERE / "index.html").as_uri())
      self.ready(page)
      return self.starter(page) if deck else page
    return relay, device
  def pair(self, first, second):
    """Add a device with real clicks, as a person would."""
    for page in (first, second):
      page.evaluate("async () => { await fileReady; $('studyDialog').close(); openStudy('syncTab'); tour(-1) }")
      page.select_option("#syncMethod", "code")
    first.click("#addButton")
    first.wait_for_function("() => $('codeDialog').open")
    code = first.input_value("#codeText")
    second.fill("#joinCode", code)
    second.click("#joinRow button:last-child")
    first.wait_for_function("() => !$('codeDialog').open")
    second.wait_for_function("() => syncSecret && !syncBusy && !syncing")
    return code
  ROWS = "() => canon([...ownRows()].filter(([key]) => !key.startsWith('[\"device')).sort(([a],[b]) => byOrder(a,b)))"
  def same(self, *pages):
    for _ in range(150):
      if len({page.evaluate(self.ROWS) for page in pages}) == 1 and not any(page.evaluate("!!syncing || syncDue") for page in pages): return
      pages[0].wait_for_timeout(100)
    self.fail("the devices don't end up the same")
  RIGHT = "i => { tracking[bank[i].id] = {viewed:'2026-12-01T00:00:00Z',correct:[{at:'2026-12-01T00:00:00Z'}]}; save() }"
  EDIT = "([i,text]) => { setQuestion(bank,bank[i].id,{...bank[i],question:text}); markEdit('questions',[bank[i].id]); save() }"

  def test_the_page_brings_its_own_icon(self):
    """Phones take it when the page is saved to the home screen. Firefox there can't use SVG and wants each kind in its own link."""
    self.assertEqual(self.page.evaluate("""() => Promise.all(['icon','apple-touch-icon'].map(async rel => {
      const image = Object.assign(new Image(),{src:document.querySelector(`link[rel="${rel}"]`).href}); await image.decode(); return [image.src.slice(0,15),image.naturalWidth,image.naturalHeight] }))"""), [["data:image/png;", 192, 192]]*2)

  def test_no_button_shares_a_name_with_the_function_it_calls(self):
    """Inside a form, a handler finds the form's fields and buttons before the app's functions."""
    self.assertEqual(self.page.evaluate("""() => [...document.querySelectorAll('*')].flatMap(element => [...element.attributes].filter(({name}) => name.startsWith('on')).flatMap(({value}) =>
      [...value.matchAll(/(?<![.\\w$])([a-z]\\w*)\\(/gi)].map(match => match[1]).filter(name => !/^(if|for|while|return|function)$/.test(name) && (name in element || element.form && name in element.form || name in document)).map(name => (element.id || element.tagName)+' calls '+name)))"""), [])

  def test_a_code_joins_a_device_and_then_everything_syncs_by_itself(self):
    relay, device = self.relay()
    first, second = device(), device()
    first.evaluate(self.RIGHT, 0)
    second.evaluate(self.RIGHT, 1)
    self.go("createDeck('Secret deck',{metadata:{mock:{count:7}},questions:bank.slice(0,30).map(q => ({...q,id:'C'+q.id,note:'Secret note'})),tracking:{}})", first)
    first.evaluate(self.RIGHT, 2)
    code = self.pair(first, second)
    self.same(first, second)
    self.assertEqual(second.evaluate(self.STATE), {"Practice Test": [2, second.evaluate("builtIn.questions.length"), None], "Secret deck": [1, 14, None]})
    second.evaluate(self.EDIT, [4, "Live?"])
    first.wait_for_function("() => readDeck('"+self.DECK+"').deck.questions[4].question === 'Live?'")
    self.same(first, second)
    self.assertIn(" on ", second.evaluate("$('deviceList').textContent || (syncShow(),$('deviceList').textContent)"), "each device lists the others")
    traffic, key = "".join(relay.heard), first.evaluate("syncSecret")
    for secret in ("Secret", "Live?", "ractice", "Chrome", key, code, code.replace("-", "")): self.assertNotIn(secret, traffic)
    third = device()
    third.evaluate("async code => { await setMethod('code'); await joinDevice(code) }", code)
    self.assertEqual(third.evaluate("[$('notice').textContent,syncSecret]"), ["That code was used or is too old. Make a new one.", ""])
    count = len(relay.heard)
    first.wait_for_timeout(2500)
    self.assertEqual(len(relay.heard), count, "nothing is sent without a reason")

  def test_devices_that_changed_things_apart_end_up_the_same(self):
    relay, device = self.relay()
    first, second = device(), device()
    self.pair(first, second)
    relay.refuse = "blocked: closed for today"
    first.evaluate(self.EDIT, [4, "Older?"])
    first.evaluate("() => { includedTags.add(JSON.stringify(['tag','Signs'])); save() }")
    second.evaluate(self.EDIT, [4, "Newer?"])
    second.evaluate(self.RIGHT, 1)
    first.evaluate(self.RIGHT, 2)
    first.evaluate("syncNow(true)")
    self.assertEqual(first.evaluate("[$('notice').textContent,$('syncLabel').textContent]"), ["Not synced: The relay refused: blocked: closed for today.", "Not synced"])
    relay.refuse = None
    for page in (first, second, first): page.evaluate("syncNow(true)")
    self.same(first, second)
    self.assertEqual(first.evaluate("[bank[4].question,Object.keys(tracking).length,includedTags.size,$('syncLabel').textContent]"), ["Newer?", 2, 1, "Sync"])
    before = first.evaluate(self.ROWS)
    relay.stored = {key: {**event, "content": "A" + event["content"][:0:-1]} for key, event in relay.stored.items()}
    first.evaluate("syncNow(true)")
    self.assertEqual(first.evaluate(self.ROWS), before, "a relay that changes things changes nothing here")
    second.evaluate("syncNow(true)")
    second.evaluate("() => { reset('correct') }")
    self.same(first, second)
    self.assertEqual(first.evaluate("Object.values(tracking).filter(row => row.correct).length"), 0, "a reset goes everywhere")

  def test_open_devices_reach_each_other_without_the_relay(self):
    relay, device = self.relay()
    first, second = device(), device()
    self.pair(first, second)
    if not first.evaluate("!!window.RTCPeerConnection"): self.skipTest("This browser has no direct connections")
    first.wait_for_function("() => [...links.values()].some(link => link.channel?.readyState === 'open')")
    first.evaluate("() => { $('studyDialog').close(); openStudy('syncTab') }")
    self.assertIn("Open now", first.evaluate("$('deviceList').textContent"))
    self.same(first, second)
    relay.refuse, relay.subscriptions = "blocked: closed", []
    first.evaluate(self.EDIT, [4, "Straight?"])
    second.wait_for_function("() => bank[4].question === 'Straight?'")
    relay.refuse = None
    third = device()
    self.pair(first, third)
    self.assertEqual(third.evaluate("bank[4].question"), "Straight?", "the relay gets it later")
    second.close()
    first.wait_for_function("() => { syncShow(); return !$('deviceList').querySelector('.online') || links.size < 2 }")

  def test_joining_never_deletes_a_deck_with_answers(self):
    relay, device = self.relay()
    first, second = device(), device()
    self.go("createDeck('Cars',{metadata:{},questions:bank.slice(0,3).map(q => ({...q,id:'C'+q.id})),tracking:{}})", first)
    first.evaluate("async () => { await fileReady; updateDecks(); $('deckList').querySelector(`[data-id='"+self.DECK+"'] [data-act=delete]`).click() }")
    first.wait_for_function("() => liveDecks(readDecks().decks).length === 1")
    second.evaluate(self.RIGHT, 1)
    self.pair(first, second)
    self.same(first, second)
    for page in (first, second): self.assertEqual({name: row[0] for name, row in page.evaluate(self.STATE).items()}, {"Practice Test": 1, "Cars": 0})
    second.evaluate("async () => { updateDecks(); $('deckList').querySelector(`.deck:not([data-id='"+self.DECK+"']) [data-act=delete]`).click() }")
    first.wait_for_function("() => typeof liveDecks === 'function' && deckId === '"+self.DECK+"'", polling=200)
    self.ready(first)
    self.same(first, second)
    self.assertEqual(list(first.evaluate(self.STATE)), ["Practice Test"], "later on, a deleted deck goes everywhere")

  def test_joining_never_deletes_a_deck_that_other_devices_use(self):
    _, device = self.relay()
    first, second = device(), device()
    first.evaluate(self.RIGHT, 0)
    self.go("createDeck('Cars',{metadata:{},questions:bank.slice(0,3).map(q => ({...q,id:'C'+q.id})),tracking:{}})", second)
    second.evaluate("async () => { await fileReady; updateDecks(); $('deckList').querySelector(`[data-id='"+self.DECK+"'] [data-act=delete]`).click() }")
    second.wait_for_function("() => liveDecks(readDecks().decks).length === 1")
    self.pair(first, second)
    self.same(first, second)
    for page in (first, second): self.assertEqual({name: row[0] for name, row in page.evaluate(self.STATE).items()}, {"Practice Test": 1, "Cars": 0})

  def test_the_code_shows_at_once_and_nothing_is_sent_until_a_device_joins(self):
    relay, device = self.relay()
    first, second = device(), device()
    first.evaluate(self.RIGHT, 0)
    first.evaluate("async () => { await fileReady; openStudy('syncTab'); tour(-1); setMethod('code') }")
    def show():
      first.click("#addButton")
      first.wait_for_function("() => $('codeStatus').textContent.startsWith('Waiting')")
    self.assertEqual(first.evaluate("() => { $('addButton').click(); return new Promise(resolve => setTimeout(() => resolve($('codeDialog').open),50)) }"), True, "before any relay answered")
    first.wait_for_function("() => $('codeStatus').textContent.startsWith('Waiting')")
    first.evaluate("() => { const {id} = bank[1]; tracking[id] = {viewed:new Date().toISOString()}; save() }")
    first.wait_for_timeout(1500)
    self.assertEqual(len(relay.stored), 1, "only the code")
    first.click("#codeDialog [aria-label=Close]")
    first.wait_for_function("() => !syncBusy")
    self.assertEqual(first.evaluate("syncSecret"), "", "nobody joined, so nothing was set up")
    show()
    first.click("#codeDialog [aria-label=Close]")
    first.wait_for_function("() => !syncBusy")
    self.pair(first, second)
    self.same(first, second)

  def test_the_code_field_puts_its_dashes_in(self):
    page = self.page
    page.evaluate("async () => { await fileReady; relayAddress = 'wss://x.example/'; await setMethod('code'); openStudy('syncTab'); tour(-1) }")
    page.evaluate("() => { window.joinDevice = () => { window.joined = $('joinCode').value } }")
    field, code = "#joinCode", "ABCD-EFGH-JKMN-PQRS"
    value = lambda: page.input_value(field)
    caret = lambda: page.evaluate("$('joinCode').selectionStart")
    page.click(field)
    page.keyboard.type("abcd")
    self.assertEqual(value(), "ABCD", "a dash only when something follows")
    page.keyboard.type("e")
    self.assertEqual((value(), caret()), ("ABCD-E", 6))
    page.keyboard.press("Backspace")
    self.assertEqual(value(), "ABCD", "deleting never gets stuck at a dash")
    page.keyboard.type("-oil")
    self.assertEqual(value(), "ABCD-011", "letters that look like digits count as them")
    for _ in range(3): page.keyboard.press("Backspace")
    page.keyboard.type("efghjkmnpqrs")
    self.assertEqual(value(), code)
    page.evaluate("$('joinCode').setSelectionRange(2,2)")
    page.keyboard.press("Backspace")
    self.assertEqual((value(), caret()), ("ACDE-FGHJ-KMNP-QRS", 1))
    page.keyboard.type("b")
    self.assertEqual((value(), caret()), (code, 2))
    page.wait_for_timeout(1000)
    self.assertIsNone(page.evaluate("window.joined"), "not while you correct it")
    page.evaluate("$('joinCode').setSelectionRange(99,99)")
    page.keyboard.type(" wss://relay.example/a-b")
    self.assertEqual(value(), code+" wss://relay.example/a-b", "an address after the code stays as typed")
    for text, expected in ((" abcd efgh jkmn pqrs ", code), ("https://a.example/x.html#join="+code+"%20wss%3A%2F%2Fr.example%2F", code+" wss://r.example/")):
      page.fill(field, text)
      self.assertEqual(value().strip(), expected)
    page.fill(field, "")
    page.keyboard.type("abcdefghjkmnpqrs")
    page.wait_for_function("code => window.joined === code", arg=code)

  CAMERA = """svg => { navigator.mediaDevices.getUserMedia = async () => {
    const canvas = Object.assign(document.createElement('canvas'),{width:1280,height:720}), paint = canvas.getContext('2d'), picture = new Image()
    picture.src = 'data:image/svg+xml,'+encodeURIComponent(svg.replace('<svg','<svg xmlns="http://www.w3.org/2000/svg" width="400" height="400"')); await picture.decode()
    const draw = () => { paint.fillStyle = '#987'; paint.fillRect(0,0,1280,720); paint.setTransform(.9,.2,-.15,.95,450,120); paint.drawImage(picture,0,0,400,400); paint.resetTransform() }
    draw(); setInterval(draw,50); return window.cameraStream = canvas.captureStream(20)
  } }"""

  def test_scanning_a_code_joins(self):
    _, device = self.relay()
    first, second = device(), device()
    first.evaluate(self.RIGHT, 0)
    for page in (first, second): page.evaluate("async () => { await fileReady; await setMethod('code'); openStudy('syncTab'); tour(-1) }")
    second.evaluate(self.CAMERA, second.evaluate("qrCode('https://example.com/some-menu')"))
    second.click("#scan")
    second.wait_for_function("() => $('codeStatus').textContent === 'That is another kind of code.'")
    second.click("#codeDialog [aria-label=Close]")
    second.wait_for_function("() => cameraStream.getTracks().every(track => track.readyState === 'ended')")
    first.click("#addButton")
    second.evaluate(self.CAMERA, first.evaluate("$('codePicture').innerHTML"))
    first.wait_for_function("() => $('codeStatus').textContent.startsWith('Waiting')")
    second.click("#scan")
    first.wait_for_function("() => !$('codeDialog').open")
    second.wait_for_function("() => syncSecret && !syncBusy && !syncing && !$('codeDialog').open")
    self.assertTrue(second.evaluate("cameraStream.getTracks().every(track => track.readyState === 'ended')"), "the camera is off again")
    self.same(first, second)

  def test_a_paused_tab_does_not_hold_up_the_sync(self):
    _, device = self.relay()
    first, second = device(), device()
    self.pair(first, second)
    self.same(first, second)
    paused = first.context.new_page()
    paused.goto((HERE / "index.html").as_uri())
    self.ready(paused)
    paused.evaluate("() => { leaving = true; navigator.locks.request('practice-sync',() => new Promise(() => {})).catch(() => {}) }")
    first.evaluate(self.RIGHT, 0)
    first.wait_for_timeout(1500)
    first.evaluate("syncShow()")
    self.assertNotIn("…", first.evaluate("$('syncStatus').textContent"), "it isn't syncing while it waits for its turn")
    second.wait_for_function("() => answeredIn(tracking) === 1")
    first.wait_for_function("() => !syncing && !syncError && !$('syncNow').classList.contains('busy')")
    self.assertEqual(first.evaluate("() => memory.seen[Object.keys(memory.seen)[0]].length"), 3)

  def test_a_long_sync_shows_how_far_it_is(self):
    page = self.page
    page.evaluate("async () => { await fileReady; await setMethod('code'); openStudy('syncTab'); tour(-1); syncStep('Sending',30,120); syncShow() }")
    bar = "[$('syncProgress').hidden,$('syncProgress').textContent,$('syncProgress progress'.split(' ')[0]).firstElementChild.value,$('syncLabel').textContent]"
    self.assertEqual(page.evaluate(bar), [False, "30 of 120", 30, "25%"])
    page.evaluate("syncStep('')")
    self.assertEqual(page.evaluate(bar)[0::3], [True, "Sync"])
    page.evaluate("syncStep('Syncing')")
    self.assertTrue(page.evaluate("$('syncProgress').hidden"), "not for a moment's work")
    page.wait_for_function("() => !$('syncProgress').hidden")

  def test_the_terminal_app_makes_the_same_rows(self):
    """Both apps sync the same data, so each has to cut it up exactly like the other."""
    try: import nostr_sdk
    except ImportError: self.skipTest("nostr-sdk is not installed")
    page = self.page
    page.evaluate(self.ANSWER)
    page.evaluate("""() => {
      run('nostrCrypto')
      const at = '2026-12-01T00:00:00.5Z', image = {src:'data:image/png;base64,'+'A'.repeat(3000)}
      tracking[bank[1].id] = {viewed:at,wrong:[{at,answer:'😀 "ü"'}],correct:[{at,guess:true}],skipped:[at]}
      for (const i of [2,3]) setQuestion(bank,bank[i].id,{...bank[i],image,question:'Edited \u2028 😀?',validation:{status:'x',marks:{'212':[[['a','b'],'a b']],'78':[]},ratio:1.0,part:0.25}})
      markEdit('questions',[bank[2].id]); markEdit('tags',['Ü']); data.metadata.tag_definitions['Ü'] = 'x'; data.metadata.sets = {'Pick':['a']}; data.filters_updated = 5; save()
    }""")
    rows = dict(page.evaluate("[...ownRows()].map(([key,value]) => [key,rowText(value)])"))
    folder = tempfile.TemporaryDirectory()
    self.addCleanup(folder.cleanup)
    folder = Path(folder.name)
    with mock.patch.object(practice, "BANK", folder / "db.json"), mock.patch.object(practice, "UI_STATE", folder / "ui"), mock.patch.object(practice, "SYNC_STATE", folder / "sync"), mock.patch.object(practice, "files_folder", lambda: folder), mock.patch.object(practice, "KEYS", {"key": "", "relay": ""}):
      memory = practice.read_memory()
      practice.write_deck(practice.BANK, {"metadata": {"demo": True}, "questions": []})
      practice.take_rows([rows], memory)
      self.assertEqual({key: text for key, text in practice.own_rows(memory).items()}, rows)
      groups = page.evaluate("[...groupRows(ownRows())].map(([name,rows]) => [name,[...rows.keys()].sort()])")
      self.assertEqual({name: sorted(rows) for name, rows in practice.group_rows(rows, memory).items()}, dict(groups))
    key = "ab"*32
    self.assertEqual(page.evaluate("key => [keyOwner(key).label('rows'),codeOwner('ABCDEFGH12345678').pubkey,keyText('sync',key),textId('é😀')]", key), [practice.Owner(key).label("rows"), practice.code_owner("ABCDEFGH12345678").pubkey, practice.key_text("sync", key), practice.text_id("é😀")])

  def test_a_removed_device_stops_and_can_join_again(self):
    _, device = self.relay()
    first, second = device(), device()
    first.evaluate(self.RIGHT, 0)
    self.pair(first, second)
    self.same(first, second)
    first.click("#deviceList button")
    second.wait_for_function("() => !syncSecret && $('syncStatus').textContent.includes('was removed')")
    second.evaluate(self.RIGHT, 5)
    first.evaluate(self.RIGHT, 6)
    first.wait_for_timeout(1500)
    self.assertEqual([page.evaluate("Object.keys(tracking).length") for page in (first, second)], [2, 2], "both keep what they had")
    self.assertEqual(first.locator("#deviceList .device").count(), 1, "only this device is left")
    self.pair(first, second)
    self.same(first, second)
    self.assertEqual(first.evaluate("Object.keys(tracking).length"), 3)

  def test_a_saved_sync_key_brings_everything_back(self):
    relay, device = self.relay()
    first, second, third = device(), device(), device()
    first.evaluate(self.RIGHT, 0)
    self.pair(first, second)
    self.same(first, second)
    first.evaluate("$('syncMore').open = true")
    first.click("text=Show key")
    key = first.input_value("#codeText")
    self.assertTrue(key.startswith("sync1"))
    for page in (first, second): page.close()
    third.evaluate(self.RIGHT, 3)
    third.evaluate("async () => { await fileReady; await setMethod('code'); openStudy('syncTab'); tour(-1) }")
    typo = key[:20]+("q" if key[20] != "q" else "p")+key[21:]
    for wrong, words in ((typo, "mistake"), (third.evaluate("keyText('nsec','ab'.repeat(32))"), "account key")):
      third.fill("#joinCode", wrong)
      third.click("#joinRow button:last-child")
      third.wait_for_function("words => $('notice').textContent.includes(words)", arg=words)
    third.fill("#joinCode", key)
    third.wait_for_function("() => syncSecret && !syncBusy && !syncing")
    self.assertEqual(third.evaluate("Object.keys(tracking).length"), 2)

  def test_an_account_can_be_made_here_and_signs_in_elsewhere(self):
    relay, device = self.relay()
    first, second = device(), device()
    first.evaluate(self.RIGHT, 0)
    second.evaluate(self.RIGHT, 1)
    for page in (first, second):
      page.evaluate("async () => { await fileReady; openStudy('syncTab'); tour(-1) }")
      page.select_option("#syncMethod", "nostr")
    first.click("#newAccount")
    first.wait_for_function("() => $('codeDialog').open")
    key = first.input_value("#codeText")
    self.assertTrue(key.startswith("nsec1"))
    first.click("#codeDialog [aria-label=Close]")
    first.wait_for_function("() => syncSecret && !syncBusy && !syncing")
    second.fill("#accountKey", "nsec1nonsense")
    second.click("#signIn")
    second.wait_for_function("() => $('notice').textContent.includes('nsec1')")
    second.fill("#accountKey", key)
    second.click("#signIn")
    second.wait_for_function("() => syncSecret && !syncBusy && !syncing")
    self.same(first, second)
    for page in (first, second):
      stored = page.evaluate("JSON.stringify(localStorage)+$('accountKey').value")
      self.assertNotIn(key, stored)
      self.assertNotIn(page.evaluate("key => fromKeyText('nsec',key)", key), stored, "the account's key isn't kept")

  def test_the_demo_never_syncs_and_gives_way_to_a_real_deck(self):
    relay, device = self.relay()
    first, demo = device(), device(deck=False)
    picture = "data:image/svg+xml;base64," + "A"*3000
    self.go("createDeck('Cars',{metadata:{tag_order:['Zeal']},questions:bank.slice(0,6).map(q => ({...q,id:'C'+q.id,image:{src:'" + picture + "'}})),tracking:{}})", first)
    first.evaluate(self.RIGHT, 0)
    first.evaluate("async () => { await fileReady; await setMethod('code'); addDevice() }")
    first.wait_for_function("() => $('codeStatus').textContent.startsWith('Waiting')")
    code = first.input_value("#codeText")
    with demo.expect_navigation(): demo.evaluate("async code => { await fileReady; await setMethod('code'); joinDevice(code) }", code)
    self.ready(demo)
    self.assertEqual(sorted(demo.evaluate(self.STATE)), ["Cars", "Practice Test"], "the demo is gone")
    self.go("openDeck(Object.keys(readDecks().decks).find(id => deckTitle(id) === 'Cars'))", demo) if demo.evaluate("deckTitle()") != "Cars" else None
    self.assertEqual(demo.evaluate("[answeredIn(tracking),bank.every(q => q.image.src.length > 3000),data.metadata.tag_order[0]]"), [1, True, "Zeal"], "with pictures and all")
    self.same(first, demo)
    self.assertEqual(first.evaluate("() => [...ownRows().keys()].filter(key => key.startsWith('[\"picture\"')).length"), 1, "a shared picture is sent once")
    self.assertNotIn("Practice Test Demo", first.evaluate(self.STATE))

  def test_answers_from_before_decks_had_ids_come_back_with_their_deck(self):
    page = self.page.context.browser.new_context().new_page()
    page.on("dialog", lambda dialog: dialog.accept())
    page.goto((HERE / "index.html").as_uri())
    self.ready(page)
    at = "2026-12-01T00:00:00Z"
    page.evaluate("""at => localStorage.setItem('practice-tracking',JSON.stringify({metadata:{sync_edits:{questions:{X3:{updated:9,writer:'1'.repeat(32),address:'1'.repeat(32)}},tags:{}}},
      tracking:{X1:{viewed:at,correct:[{at}]}},questions:['X1','X2',{...bank[0],id:'X3',question:'Mine?'}]}))""", at)
    page.reload()
    self.ready(page)
    page.wait_for_function("() => $('notice').textContent.includes('answers from before')")
    deck = page.evaluate("JSON.stringify({metadata:{title:'Old deck'},questions:['X1','X2','X3'].map(id => ({...bank[0],id})),tracking:{}})")
    with page.expect_navigation(): page.set_input_files("#import", {"name": "old.json", "mimeType": "application/json", "buffer": deck.encode()})
    self.ready(page)
    page.wait_for_function("() => localStorage['practice-tracking'] === undefined")
    self.assertEqual(page.evaluate("[deckTitle(),Object.keys(tracking).join(),questionById('X3').question]"), ["Old deck", "X1", "Mine?"])

  def test_a_camera_that_is_refused_or_missing_says_so(self):
    page = self.page
    page.evaluate("async () => { await fileReady; relayAddress = 'wss://x.example/'; await setMethod('code'); openStudy('syncTab'); tour(-1) }")
    for name, words in (("NotAllowedError", "allowed"), ("NotFoundError", "No camera")):
      page.evaluate("name => { navigator.mediaDevices.getUserMedia = async () => { throw new DOMException('x',name) } }", name)
      page.click("#scan")
      page.wait_for_function("words => $('codeStatus').textContent.includes(words)", arg=words)
      page.click("#codeDialog [aria-label=Close]")
    page.evaluate("Object.defineProperty(navigator,'mediaDevices',{value:undefined,configurable:true})")
    page.evaluate("() => { HTMLInputElement.prototype.click = function() { window.picked = [this.type,this.capture] } }")
    page.click("#scan")
    self.assertEqual(page.evaluate("picked"), ["file", "environment"])

  def test_a_new_sync_key_shuts_a_lost_device_out(self):
    relay, device = self.relay()
    first, lost = device(), device()
    first.evaluate(self.RIGHT, 0)
    self.pair(first, lost)
    self.same(first, lost)
    old = first.evaluate("keyOwner(syncSecret).pubkey")
    first.evaluate("$('syncMore').open = true")
    first.click("#newKey")
    first.wait_for_function("() => !syncBusy && $('notice').textContent.startsWith('New sync key')")
    self.assertLessEqual(sum(owner == old for owner, _ in relay.stored), 2, "only the word that the key was changed is left, and maybe a greeting")
    lost.wait_for_function("() => !syncSecret")
    lost.evaluate(self.RIGHT, 5)
    self.assertIn("The sync key was changed", lost.evaluate("$('syncStatus').textContent"))
    first.evaluate("syncNow(true)")
    self.assertEqual((first.evaluate("Object.keys(tracking).length"), lost.evaluate("Object.keys(tracking).length")), (1, 2))

  def test_a_change_goes_out_at_once_and_nothing_is_read_twice(self):
    relay, device = self.relay()
    first, second = device("window.RTCPeerConnection = undefined"), device("window.RTCPeerConnection = undefined")
    self.pair(first, second)
    self.same(first, second)
    first.wait_for_timeout(1500)
    relay.heard.clear()
    first.evaluate(self.RIGHT, 3)
    self.same(first, second)
    self.assertEqual([json.loads(text)[0] for text in relay.heard], ["EVENT"], "one message, without asking first")
    relay.heard.clear()
    self.assertEqual(first.evaluate("async () => { let read = 0; const once = readEvent; readEvent = (...rest) => (read++,once(...rest)); await syncNow(true); return read }"), 0, "pressing Sync reads only what is new")
    self.assertEqual([json.loads(text)[0] for text in relay.heard], ["REQ", "CLOSE"])

  def test_only_one_outside_server_is_used_and_none_when_turned_off(self):
    self.assertEqual(self.page.evaluate("""async () => {
      const asked = [], set = checked => $('syncDirect').onchange({target:{checked}})
      serverAnswers = async address => { asked.push(address); return asked.length > 1 }
      set(true); const found = [await serverNow(),await serverNow()].map(list => list.map(({urls}) => urls)), count = asked.length
      set(false); return [found,count,await serverNow(),asked.length]
    }"""), [[["stun:stun.nextcloud.com:443"]] * 2, 2, [], 2])

  def test_a_relay_cannot_change_when_something_was_sent(self):
    page = self.page
    self.assertEqual(page.evaluate("""async () => {
      run('nostrCrypto')
      const owner = keyOwner('1'.repeat(64)), event = await sealEvent(owner,'x',{rows:[]},1000), read = event => readEvent(owner,event).then(() => true,() => false)
      return [await read(event),await read(JSON.parse(JSON.stringify({...event,created_at:2000})))]
    }"""), [True, False])

  def test_an_account_is_asked_once_and_nothing_goes_out_unencrypted(self):
    relay, device = self.relay()
    # The signer only pretends to encrypt, but in the right form. `lazy` makes it hand back the plain text.
    signer = """window.asked = []; window.nostr = {getPublicKey:async () => (asked.push('key'),keyOwner('1'.repeat(64)).pubkey),signEvent:async event => (asked.push('sign'),keyOwner('1'.repeat(64)).signEvent(event)),
      nip44:{encrypt:async (key,text) => (asked.push('encrypt'),window.lazy ? text : keyOwner('1'.repeat(64)).nip44.encrypt(key,text)),decrypt:async (key,text) => (asked.push('decrypt'),keyOwner('1'.repeat(64)).nip44.decrypt(key,text))}}"""
    first, second = device(signer), device(signer)
    first.evaluate(self.RIGHT, 0)
    start = "async () => { await setMethod('nostr'); syncBy = 'extension'; saveSyncSettings(); await sync() }"
    first.evaluate("() => { window.lazy = true }")
    first.evaluate(start)
    self.assertEqual(first.evaluate("$('notice').textContent"), "Your signer did not encrypt the text, so nothing was sent.")
    self.assertEqual(relay.stored, {})
    first.evaluate("() => { window.lazy = false }")
    first.evaluate(start)
    second.evaluate(start)
    self.same(first, second)
    self.assertEqual((second.evaluate("Object.keys(tracking).length"), second.evaluate("asked")), (1, ["key", "decrypt"]))
    second.reload()
    self.ready(second)
    second.evaluate(self.RIGHT, 1)
    self.same(first, second)
    self.assertEqual((first.evaluate("Object.keys(tracking).length"), second.evaluate("asked")), (2, []), "after that, the device signs by itself")

  def test_loading_adds_or_replaces_and_a_failure_loses_nothing(self):
    self.page.evaluate(self.ANSWER)
    self.assertIn("added", self.load("add"))
    self.assertEqual(self.answers(), 2)
    self.assertIn("replaced", self.load("replace"))
    self.assertEqual(self.answers(), 1)
    self.page.evaluate("() => { mergeBank = () => { throw Error('broken') } }")
    self.assertIn("broken", self.load("replace"))
    self.assertEqual(self.answers(), 1)

  def everything(self):
    """Two decks with answers, an edit, and settings. Return the file they are saved in."""
    self.page.evaluate(self.ANSWER)
    self.page.evaluate("() => { setQuestion(bank,bank[5].id,{...bank[5],question:'Edited?'}); markEdit('questions',[bank[5].id]); study.newPerDay = 7; saveStudy(study); foldFilters(false) }")
    self.go("createDeck('Cars',{metadata:{},questions:bank.slice(0,3).map(q => ({...q,id:'C'+q.id})),tracking:{}})")
    self.page.evaluate(self.ANSWER)
    self.page.evaluate("() => { relay = relayAddress = 'wss://relay.example/'; syncSecret = 'a'.repeat(64); syncBy = 'amber'; amber = {key:[7,7,7],bunker:{pubkey:'b'.repeat(64),relays:[]}}; saveSyncSettings() }")
    return self.page.evaluate("everythingText()")
  STATE = "() => Object.fromEntries(liveDecks(readDecks().decks).map(id => { const {deck} = readDeck(id); return [deckTitle(id),[answeredIn(deck.tracking),deck.questions.length,deck.study?.newPerDay ?? null]] }))"

  def test_a_file_holds_every_deck_and_setting_but_no_keys(self):
    text = self.everything()
    count = self.page.evaluate("builtIn.questions.length")
    expected = {"Practice Test": [1, count, 7], "Cars": [1, 3, None]}
    self.assertEqual(self.page.evaluate(self.STATE), expected)
    file = json.loads(text)
    self.assertEqual((len(file["questions"]), len(file["decks"]), file["settings"]["practice-relay"], file["settings"]["practice-filters-open"]), (count, 1, "wss://relay.example/", 1))
    for secret in ("a" * 64, "b" * 64, "[7,7,7]", "bunker", "practice-nostr"): self.assertNotIn(secret, text)
    self.reset()
    self.assertEqual(self.page.evaluate(self.STATE), {"Practice Test Demo": [2, count, None]})
    with self.page.expect_navigation(): self.load_text(text, wait=False)
    self.ready(self.page)
    self.assertEqual(self.page.evaluate(self.STATE), expected, "the decks take the place of a demo that nobody used")
    self.assertEqual(self.page.evaluate("[questionById(builtIn.questions[5].id).question,relay,$('filterBody').hidden]"), ["Edited?", "", False], "syncing stays off")
    self.load_text(text)
    self.assertEqual(self.page.evaluate(self.STATE), expected, "loading it twice changes nothing")

  def test_loading_everything_adds_or_replaces_in_every_deck(self):
    text = self.everything()
    self.page.evaluate("() => { clearSync(); tracking[bank[1].id] = {viewed:'2026-12-02T00:00:00Z',correct:[{at:'2026-12-02T00:00:00Z'}]}; save() }")
    self.go("openDeck('"+self.DECK+"')")
    self.page.evaluate("() => { tracking[bank[1].id] = {viewed:'2026-12-02T00:00:00Z',correct:[{at:'2026-12-02T00:00:00Z'}]}; save() }")
    answered = lambda: {name: row[0] for name, row in self.page.evaluate(self.STATE).items()}
    self.load_text(text)
    self.assertEqual(answered(), {"Practice Test": 2, "Cars": 2})
    self.load_text(text, "replace")
    self.assertEqual(answered(), {"Practice Test": 1, "Cars": 1})
    self.page.evaluate("() => { openDecks(); [...document.querySelectorAll('#deckList .deck')].find(row => row.textContent.includes('Cars')).querySelector('[data-act=delete]').click() }")
    self.assertEqual(answered(), {"Practice Test": 1})
    self.assertIn("New: Cars", self.load_text(text))
    self.assertEqual(answered(), {"Practice Test": 1, "Cars": 1}, "a file brings back a deleted deck")

  def test_a_deck_that_cannot_be_read_does_not_stop_a_save_and_a_file_repairs_it(self):
    text = self.everything()
    self.go("clearSync(); openDeck('"+self.DECK+"')")
    self.page.evaluate("() => localStorage.setItem(dataKey(Object.keys(readDecks().decks).find(id => deckTitle(id) === 'Cars')),'{')")
    with self.page.expect_download() as saved: self.page.evaluate("download()")
    self.assertIn("Left out, because it can’t be read: Cars", self.notice())
    self.assertEqual(json.loads(Path(saved.value.path()).read_text(encoding="utf-8"))["decks"], [])
    self.load_text(text)
    self.assertEqual(self.page.evaluate(self.STATE)["Cars"], [1, 3, None])

  def test_a_linked_file_keeps_all_decks_the_same_on_two_devices(self):
    disk = {"text": ""}
    def device():
      page = self.context.browser.new_context().new_page()
      page.on("dialog", lambda dialog: dialog.accept())
      page.expose_function("readDisk", lambda: disk["text"])
      page.expose_function("writeDisk", lambda text: disk.update(text=text, writes=disk.get("writes", 0) + 1))
      page.add_init_script("""window.showOpenFilePicker = async () => [handle]
        const handle = {name:'all.json',requestPermission:async () => 'granted',queryPermission:async () => 'granted',getFile:async () => { const text = await readDisk(); return new File([text],'all.json',{lastModified:text.length+1}) },
          createWritable:async () => { let text; return {write:async part => { text = part },close:() => writeDisk(text),abort:async () => {}} }}
        addEventListener('DOMContentLoaded',() => { const wait = setInterval(() => { if (typeof fileMemory === 'function') { clearInterval(wait); fileMemory = async value => { if (value !== undefined) sessionStorage.linked = value ? 1 : ''; return sessionStorage.linked ? handle : undefined } } }) })""")
      page.goto((HERE / "index.html").as_uri())
      self.ready(page)
      return self.starter(page)
    def settle(page): page.evaluate("async () => { await fileReady; while (!await refreshFile()) await new Promise(done => setTimeout(done,20)); await fileQueue; await new Promise(done => setTimeout(done)); await fileQueue }")
    def link(page):
      page.evaluate("async () => { await fileReady; await linkFile() }")
      settle(page)
    first, second = device(), device()
    first.evaluate(self.ANSWER)
    self.go("createDeck('Cars',{metadata:{},questions:bank.slice(0,3).map(q => ({...q,id:'C'+q.id})),tracking:{}})", first)
    first.evaluate(self.ANSWER)
    link(first)
    link(second)
    self.assertEqual(second.evaluate(self.STATE), first.evaluate(self.STATE))
    second.evaluate("() => { tracking[bank[2].id] = {viewed:'2026-12-02T00:00:00Z',correct:[{at:'2026-12-02T00:00:00Z'}]}; save() }")
    settle(second), settle(first)
    self.assertEqual({name: row[0] for name, row in first.evaluate(self.STATE).items()}, {"Practice Test": 2, "Cars": 1}, "a deck that is not open is updated too")
    writes = disk["writes"]
    for page in (second, first, second, first): settle(page)
    self.assertEqual(disk["writes"], writes, "nothing is written without a reason")
    second.evaluate("() => { openDecks(); [...document.querySelectorAll('#deckList .deck')].find(row => row.textContent.includes('Cars')).querySelector('[data-act=delete]').click() }")
    settle(second)
    first.wait_for_function("() => typeof liveDecks === 'function' && liveDecks(readDecks().decks).length === 1 && deckId === '"+self.DECK+"'", polling=200)  # The deck it had open is gone, so the page starts again.
    self.ready(first)
    settle(first)
    self.assertEqual((list(first.evaluate(self.STATE)), json.loads(disk["text"])["decks"]), (["Practice Test"], []), "a deleted deck goes everywhere")

  def test_a_linked_file_changed_elsewhere_is_combined(self):
    self.page.evaluate(self.ANSWER)
    changed = self.page.evaluate("""async () => {
      const at = '2026-12-03T00:00:00Z', answer = row => ({viewed:at,correct:[{at}],...row}), file = {text:JSON.stringify({metadata:data.metadata,questions:bank,tracking:{[bank[1].id]:answer()}}),writes:0}
      window.disk = file; fileMemory = async () => {}
      window.showOpenFilePicker = async () => [{name:'db.json',requestPermission:async () => 'granted',getFile:async () => new File([file.text],'db.json'),createWritable:async () => { let text; return {write:async part => { text = part },close:async () => { file.text = text; file.writes++ }} }}]
      const settled = async () => { await fileQueue; await new Promise(done => setTimeout(done)); await fileQueue; return Object.keys(JSON.parse(file.text).tracking).length }
      await fileReady; await linkFile(); const linked = await settled()
      const other = JSON.parse(file.text); other.tracking[bank[2].id] = answer(); file.text = JSON.stringify(other)
      tracking[bank[3].id] = answer(); save(); const both = await settled(), writes = file.writes
      await refreshFile(); await settled()
      const idle = file.writes-writes, theirs = JSON.parse(file.text), later = Date.now()+9, id = '0'.repeat(32), edit = (q,text) => ({...q,question:text})
      theirs.questions[4] = edit(theirs.questions[4],'Theirs?'); theirs.metadata.sync_edits.questions[bank[4].id] = {updated:later,writer:id,address:id}; file.text = JSON.stringify(theirs)
      setQuestion(bank,bank[5].id,edit(bank[5],'Ours?')); markEdit('questions',[bank[5].id]); save(); await settled()
      return [linked,both,idle,...[4,5].flatMap(i => [bank[i].question,JSON.parse(file.text).questions[i].question])]
    }""")
    self.assertEqual(changed, [2, 4, 0, "Theirs?", "Theirs?", "Ours?", "Ours?"], "linking keeps both sides' answers, so does a change by another program, and nothing is written without a reason")
    self.assertEqual(self.answers(), 4)
    self.page.evaluate("async () => { disk.text = JSON.stringify({metadata:{title:'Other'},questions:[{...bank[0],id:'Z',question:'Z?',sources:[]}],tracking:{}}); await linkFile(); await fileQueue }")
    self.assertEqual((self.answers(), self.page.evaluate("Object.keys("+self.STATE.split("=>", 1)[1]+")"), len(json.loads(self.page.evaluate("disk.text"))["decks"])), (4, ["Practice Test", "Other"], 1), "another deck in the file comes beside yours")

  def test_loading_a_file_asks_before_it_ends_a_mock_exam(self):
    self.page.evaluate("() => { window.confirm = message => { asked = message; return false }; return start('exam') }")
    self.load("add", wait=False)
    self.assertEqual(self.page.evaluate("() => [state,asked]"), ["quiz", "End without saving a score?"])

  def test_every_storage_failure_offers_a_way_out(self):
    for name, reset in (("NS_ERROR_FAILURE", True), ("SecurityError", False), ("QuotaExceededError", False)):
      self.page = self.open()
      self.page.evaluate(self.BREAK, name)
      for action in ("save()", "createDeck('New')", "try { saveSyncSettings() } catch (error) { notice(why(error),true) }"):
        self.page.evaluate(f"() => {{ $('notice').hidden = true; {action} }}")
        self.assertEqual(("Save a copy" in self.notice(), "Reset app" in self.notice()), (True, reset), f"{name}: {action}")

  def test_the_editor_marks_only_real_changes(self):
    save = "([kind,id,field,value]) => { openEditor(kind); editItem(kind,id); if (field) $(field).value = value; $(kind+'Form').requestSubmit(); return Object.values(editVersions()).flatMap(Object.keys) }"
    first = self.page.evaluate("bank[0].id")
    self.assertEqual(self.page.evaluate(save, ["question", first, "", ""]), [])
    self.assertEqual(self.page.evaluate(save, ["tag", "Signs", "", ""]), [])
    self.assertEqual(self.page.evaluate(save, ["tag", "Signs", "editTagName", "a, b"]), [], "a comma separates tags")
    self.assertEqual(self.page.evaluate(save, ["question", first, "editTopic", "Other"]), [first])

  def test_a_renamed_deck_keeps_its_name_in_a_saved_file(self):
    self.page.evaluate("async () => { await fileReady; prompt = () => 'My cars'; openDecks(); document.querySelector('#deckList [data-act=rename]').click() }")
    self.assertEqual(self.page.evaluate("JSON.parse(everythingText()).metadata.title"), "My cars")

  def test_each_screen_has_the_focus(self):
    focus = lambda script: self.page.evaluate("async () => { " + script + "; return document.activeElement.id }")
    self.assertEqual(focus("await start('practice')"), "prompt")
    self.assertEqual(focus("finish('early')"), "resultTitle")
    self.assertEqual(focus("home()"), "pageTitle")

  def test_tab_reaches_the_buttons_in_a_message(self):
    self.page.evaluate("() => notice('Problem. [Save a copy], then [Reset app].',true)")
    self.page.keyboard.press("Tab")
    self.assertEqual(self.page.evaluate("() => document.activeElement.textContent"), "Save a copy")


def run(name):
  """Run one test. Returns its name, how long it took, what went wrong and whether it was skipped."""
  result, began = unittest.TestResult(), perf_counter()
  unittest.defaultTestLoader.loadTestsFromName(name, sys.modules[__name__]).run(result)
  return name, perf_counter() - began, "\n".join(text for _, text in result.failures + result.errors), len(result.skipped)


def main(words):
  every, words = "--all" in words, [word.lower() for word in words if word != "--all"]
  names = [f"{case.__name__}.{name}" for case in globals().values() if isinstance(case, type) and issubclass(case, unittest.TestCase) for name in unittest.defaultTestLoader.getTestCaseNames(case)]
  names = [name for name in names if not words or any(word in name.lower() for word in words)]
  if not names: return "No test has that in its name."
  notes = Path(tempfile.gettempdir()) / "practice-tests.json"
  try: seconds, failed = json.loads(notes.read_text(encoding="utf-8"))
  except (OSError, ValueError): seconds, failed = {}, []
  names.sort(key=lambda name: (name not in failed, seconds.get(name, 0)))
  # Starting the extra processes takes about half a second each, so they have to win back more than that.
  total, workers = sum(seconds.get(name, 0) for name in names), min(os.cpu_count() or 1, 8)
  pool = Pool(workers) if total - max([total / workers, *(seconds.get(name, 0) for name in names)]) > 1 else None
  began, done, skipped, broken = perf_counter(), 0, 0, []
  for name, took, problem, skips in (pool.imap_unordered if pool else map)(run, names):
    done, skipped, seconds[name] = done + 1, skipped + skips, round(took, 4)
    failed = [other for other in failed if other != name] + [name] * bool(problem)
    if problem:
      broken.append(name)
      print(f"FAILED {name}\n{problem}")
      if not every: break
  if pool: pool.terminate()
  notes.write_text(json.dumps([seconds, failed]), encoding="utf-8")
  print(f"{done - len(broken) - skipped} passed, {len(broken)} failed, {skipped} skipped, {len(names) - done} not run, in {perf_counter() - began:.1f} s{f' with {workers} processes' if pool else ''}.")
  return int(bool(broken))


if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
