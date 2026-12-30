"""Negative controls for proof export handling. No compiler is needed here."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from tools import kernel_check as kc
from tools import unary_export as unary


class GraphChecks(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.path = self.folder / "small.jsonl"
        self.roots = ["PNP.Pure.item"]
        self.meta = {"meta": {"lean": {"version": "4.36.0"}, "format": {"version": "3.1.0"}}}
        self.head = [self.meta, *[
            {"in": i, "str": {"pre": i - 1, "str": part}}
            for i, part in enumerate(("PNP", "Pure", "item"), start=1)]]
        self.end = {"thm": {"name": 3, "type": 0, "value": 1}}

    def raw(self, rows):
        self.path.write_text("".join(json.dumps(r) + "\n" for r in rows), encoding="utf-8")
        return self.path

    def test_blocked_declaration_cases(self):
        for row in ({"axiom": {"name": 3}}, {"opaque": {}}, {"quot": {}},
                    {"inductive": {"types": [{"isUnsafe": True}]}},
                    {"def": {"safety": "unsafe"}}, {"thm": {"name": 3}},
                    {"ie": 0, "strVal": "test"}, self.end):
            with self.subTest(row=row), self.assertRaises(ValueError):
                kc.inspect_export(self.raw([*self.head, row, self.end]), self.roots, "4.36.0")

    def test_root_and_version_guards(self):
        with self.assertRaises(ValueError):
            kc.inspect_export(self.raw(self.head), self.roots, "4.36.0")
        with self.assertRaises(ValueError):
            kc.inspect_export(self.raw([*self.head, self.end]), self.roots, "3.0")
        with self.assertRaises(ValueError):
            kc.inspect_export(self.raw([*self.head, {"ie": 0, "natVal": "0"}, self.end]),
                              self.roots, "4.36.0", unary=True)
        for roots in ([], self.roots * 2, ["Elsewhere.item"], ["PNP.Pure."]):
            with self.subTest(value=roots), self.assertRaises(ValueError):
                kc.read_roots(self.raw([{"roots": roots}]))
        self.assertEqual(self.roots, kc.read_roots(self.raw([{"roots": self.roots}])))

    def test_rewrite_deduplicates_constructor_terms(self):
        rows = [
            *self.head,
            {"in": 4, "str": {"pre": 0, "str": "Nat"}},
            {"in": 5, "str": {"pre": 4, "str": "zero"}},
            {"in": 6, "str": {"pre": 4, "str": "succ"}},
            {"ie": 0, "const": {"name": 5, "us": []}},
            {"ie": 1, "natVal": "0"},
            {"ie": 2, "natVal": "1"},
            {"ie": 3, "const": {"name": 6, "us": []}},
            {"ie": 4, "app": {"fn": 3, "arg": 1}},
            {"ie": 5, "app": {"fn": 3, "arg": 4}},
            {"ie": 6, "natVal": "2"},
            {"thm": {"name": 3, "type": 5, "value": 6}},
        ]
        out = self.folder / "test.jsonl"
        result = unary.translate(self.raw(rows), out)
        self.assertEqual(result, {"expressions_before": 7, "expressions_after": 4,
                                  "largest_constructor_numeral": 2})
        translated = [json.loads(x) for x in out.read_bytes().splitlines()]
        self.assertEqual(translated[-1]["thm"], {"name": 3, "type": 3, "value": 3})
        self.assertTrue(all("natVal" not in item for item in translated))
        self.assertEqual(kc.inspect_export(out, self.roots, "4.36.0", unary=True)["declarations"], 1)
        with self.assertRaises(FileExistsError):
            unary.translate(self.path, out)

    def test_rewrite_fails_on_bad_shapes(self):
        for j, row in enumerate(({"ie": 10, "bvar": 0}, {"ie": 0, "natVal": "-1"}, {"unknown": {}})):
            with self.subTest(row=row), self.assertRaises(ValueError):
                unary.translate(self.raw([*self.head, row]), self.folder / f"out-{j}")
