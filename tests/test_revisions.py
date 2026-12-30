"""Check Git pointers separately from the evidence ledger's string fields."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]
EVENTS = ROOT / ".mathbox/events"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


class RevisionChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.events = {f"E{p.stem}": json.loads(p.read_bytes())["payload"]
                      for p in EVENTS.glob("[0-9]*.json")}
        # The journal is immutable. E000125 reopens the metadata and E000127
        # and E000128 give the verified replacement revision for the two fields.
        cls.revisions = {}
        for event, payload in cls.events.items():
            for field, value in payload.items():
                if field.endswith("_revision"):
                    cls.revisions[event, field] = value
        for old, new, key in (("E000119", "E000127", "result_revision"),
                              ("E000120", "E000128", "current_revision")):
            if cls.revisions[old, key] != "git:undefined":
                raise ValueError(f"Historical event {old} has changed")
            cls.revisions[old, key] = cls.revisions[new, key]

    def test_correction_is_explicit(self):
        self.assertEqual(self.events["E000125"]["reopens"], "E000120")
        self.assertEqual(self.events["E000119"]["artifacts"], self.events["E000127"]["artifacts"])
        self.assertEqual(self.events["E000128"]["results"], ["E000127"])
        for event, key in (("E000119", "result_revision"), ("E000120", "current_revision")):
            self.assertEqual(self.revisions[event, key], "git:65072055adb56c06af9acf834bcbb8153cf3075b")

    def test_all_git_references(self):
        self.assertTrue(self.revisions)
        for pair, value in self.revisions.items():
            with self.subTest(pointer=pair):
                self.assertIsNotNone(re.fullmatch(r"git:[0-9a-f]{40}", value))

    def test_checkpoint_blobs_with_full_history(self):
        if not (ROOT / ".git").exists() or git("rev-parse", "--is-shallow-repository").strip() != b"false":
            self.skipTest("Git blob check requires a full checkout")
        commits = set(git("rev-list", "HEAD").decode("ascii").splitlines())
        checked = set()
        for (event, key), value in self.revisions.items():
            commit = value.removeprefix("git:")
            self.assertIn(commit, commits, event)
            if key != "result_revision":
                continue
            for pin in self.events[event]["artifacts"]:
                name = commit + ":" + pin["path"]
                if (name, pin["sha256"]) in checked:
                    continue
                with self.subTest(event=event, path=pin["path"]):
                    self.assertEqual(hashlib.sha256(git("cat-file", "blob", name)).hexdigest(),
                                     pin["sha256"])
                checked.add((name, pin["sha256"]))
        self.assertTrue(checked)
