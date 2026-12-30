"""Regression checks for theorem lists exceeding Windows argv limits."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import kernel_check as kc


class ExportRoots(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)

    def test_long_ordered_selection(self):
        names = [f"PNP.Pure.Tape.Window.t{i}" for i in reversed(range(3000))]
        self.assertGreater(len(" ".join(names)), 32767)
        with patch.object(kc, "invoke") as run:
            target = kc.export_roots(self.base, names, {})
            self.assertEqual(target, self.base / "direct.jsonl")
            roots = self.base / "roots.txt"
            self.assertEqual(roots.read_bytes(), "\n".join(names).encode("ascii"))
            self.assertEqual(run.call_args.args,
                             ("lean", "-t", "0", "--run", "tools/ExportRoots.lean", roots))
            with self.assertRaises(FileExistsError):
                kc.export_roots(self.base, names, {})
            run.assert_called_once()

    def test_invalid_lists(self):
        with patch.object(kc, "invoke") as run:
            for names in ([], ["PNP.Pure.a\nPNP.Pure.b"], ["PNP.Pure.b"] * 2,
                          ["PNP.unknown.a"]):
                with self.assertRaises(ValueError):
                    kc.export_roots(self.base, names, {})
            run.assert_not_called()

    def test_selection_changes(self):
        def modify(*args, **kwargs):
            args[-1].write_bytes(b"PNP.Pure.missing")

        with patch.object(kc, "invoke", side_effect=modify):
            with self.assertRaisesRegex(ValueError, "selection changed"):
                kc.export_roots(self.base, ["PNP.Pure.sample"], {})
