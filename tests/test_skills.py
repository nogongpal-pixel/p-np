"""Offline integrity and non-overwrite checks for the project harness."""
from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tools import skills


class SkillLockTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.dest = self.base / ".agents" / "skills"
        self.spec = skills.read_lock()
        self.lock = self.base / "lock.json"

    def use_spec(self, spec):
        self.lock.write_text(json.dumps({"format": 1, "sources": spec}), encoding="utf-8")
        with patch.object(skills, "LOCK", self.lock):
            return skills.read_lock()

    def test_inventory(self):
        self.assertEqual([11, 9, 332], [len(s["paths"]) for s in self.spec])
        self.assertTrue(skills.EXTRAS <= self.spec[-1]["paths"].keys())
        with patch("sys.argv", ["skills.py", "list"]), contextlib.redirect_stdout(io.StringIO()) as f:
            self.assertEqual(skills.main(), 0)
            self.assertEqual(len(f.getvalue().splitlines()), 352)

    def test_bad_source_and_unsafe_path(self):
        for key, value in (("repo", "owner/untrusted"), ("revision", "main"),
                           ("paths", {"skills/../../escape": "0" * 64}),
                           ("paths", {"skills/lean-proof": "0" * 64}),
                           ("paths", {"skills/ok": "not-a-hash"})):
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                self.use_spec([{**self.spec[0], key: value}, *self.spec[1:]])

    def test_integrity(self):
        folder = self.dest / "sample"
        folder.mkdir(parents=True)
        with self.assertRaises(ValueError):
            skills.fingerprint(folder)
        (folder / "SKILL.md").write_bytes(b"A")
        (folder / "notes.md").write_bytes(b"B")
        digest = skills.fingerprint(folder)
        src = [{"repo": "example/demo", "paths": {"skills/sample": digest}}]
        self.assertEqual(skills.check(src, self.dest), {})
        (folder / "notes.md").rename(folder / "changed.md")
        with self.assertRaises(ValueError):
            skills.check(src, self.dest)
        self.assertEqual((folder / "changed.md").read_bytes(), b"B")

    def test_restore_with_offline_fixture(self):
        tool = self.base / "fixture.py"
        tool.write_text(
            "import sys, pathlib\n"
            "dst = pathlib.Path(sys.argv[sys.argv.index('--dest') + 1]) / 'sample'\n"
            "dst.mkdir()\n"
            "(dst / 'SKILL.md').write_bytes(b'fixture')\n", encoding="utf-8")
        sample = self.base / "source"
        sample.mkdir()
        (sample / "SKILL.md").write_bytes(b"fixture")
        src = [{"repo": "example/demo", "revision": "0" * 40,
                "paths": {"skills/sample": skills.fingerprint(sample)}}]
        with patch.object(skills, "ROOT", self.base), patch.object(skills, "TARGET", self.dest):
            missing = skills.check(src, self.dest)
            with self.assertRaises(ValueError):
                skills.restore(src, missing, self.base / "not-present")
            with self.assertRaises(ValueError):
                skills.restore(src, {"example/demo": {"skills/sample": "0" * 64}}, tool)
            self.assertFalse(self.dest.exists())
            skills.restore(src, missing, tool)
            self.assertEqual(skills.check(src, self.dest), {})
            skills.restore(src, {}, tool)
            with self.assertRaises(FileExistsError):
                skills.restore(src, missing, tool)
            self.assertEqual((self.dest / "sample/SKILL.md").read_bytes(), b"fixture")


if __name__ == "__main__":
    unittest.main()
