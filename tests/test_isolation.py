"""Regression checks for the isolated proof audit and graph comparison."""
import json
from pathlib import Path
import tempfile
import unittest

from tools import kernel_check as kc
from tools.pure_sources import compare_binders, isolate, part


class PureAuditChecks(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.base = Path(folder.name)
        self.hyg = [
            {"in": 1, "str": {"pre": 0, "str": "_hygCtx"}},
            {"in": 2, "num": {"i": 5, "pre": 1}},
            {"in": 3, "str": {"pre": 2, "str": "binder"}},
            {"ie": 0, "lam": {"name": 3, "type": 1, "body": 2}},
        ]
        self.other = [*self.hyg]
        self.other[1] = {"in": 2, "num": {"i": 9, "pre": 1}}

    def compare(self, a, b):
        paths = [self.base / "left", self.base / "right"]
        for p, rows in zip(paths, [a, b]):
            p.write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")
        return compare_binders(*paths)

    def test_only_hygiene_changes(self):
        self.assertEqual(self.compare(self.hyg, self.other),
                         {"hygiene_counters": 1, "renamed_binders": 1})
        self.assertEqual(self.compare(self.hyg, self.hyg)["renamed_binders"], 0)
        for bad in (self.other[:-1], self.other + self.other, self.other[:-1] + [{"ie": 0, "bvar": 1}]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.compare(self.hyg, bad)
        with self.assertRaises(ValueError):
            self.compare(self.hyg[1:], self.other[1:])

    def test_protected_names(self):
        for row in ({"ie": 1, "const": {"name": 2}},
                    {"ie": 1, "proj": {"typeName": 3}},
                    {"il": 0, "param": 3},
                    {"thm": {"name": 1, "levelParams": [2]}},
                    {"def": {"name": 3}},
                    {"inductive": {"types": [], "ctors": [{"name": 1, "induct": 3}], "recs": []}},
                    {"inductive": {"types": [], "ctors": [],
                                   "recs": [{"name": 1, "rules": [{"ctor": 3}]}]}},
                    {"unknown": 1}):
            with self.subTest(row=row), self.assertRaises(ValueError):
                self.compare(self.hyg + [row], self.other + [row])

    def test_parts_and_modules(self):
        folder = self.base / "isolated"
        order = isolate(kc.source_order(), folder)
        for name, src in order:
            if name.startswith("PNP.Pure"):
                self.assertEqual(src.read_bytes(), (folder / src).read_bytes())
            elif name != "PNP":
                text = (folder / src).read_text(encoding="utf-8")
                self.assertTrue(text.startswith("import Init\n"))
                self.assertNotIn("Classical", text)
                self.assertNotIn("propext", text)
        with self.assertRaises(FileExistsError):
            isolate(order, folder)
        with self.assertRaises(ValueError):
            isolate([("PNP.Unknown", Path("missing.lean"))], self.base / "unknown")
        for txt in ["x..x..y", "y..x", "x.."]:
            with self.assertRaises(ValueError):
                part(txt, "x", "y")

    def test_public_theorem_census(self):
        file = self.base / "dummy.lean"
        file.write_text("#print axioms PNP.Pure.b\n", encoding="utf-8")
        order = [("PNP.PureTest", file)]
        good = "Checked 5\nPNP.Pure.a\nPNP.Pure.b"
        self.assertEqual(kc.audit_isolated(good, order), (["PNP.Pure.a", "PNP.Pure.b"], 5))
        for bad in ("", good[2:], good + "\nPNP.Pure.b", "Checked 0\nPNP.Pure.b",
                    "Checked 1\nPNP.Pure.a", "Checked 4\nPNP.Pure.b\nPNP.Pure.a"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                kc.audit_isolated(bad, order)
