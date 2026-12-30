"""All safe project declarations and the portable six-graph bundle."""
import json
from pathlib import Path
import tempfile
import unittest

from tools import export_all as ea, proof_pack as pp
if __package__:
    from . import test_proof_pack as portable
else:
    import test_proof_pack as portable


def row(path, kind="def", **kwargs):
    return dict({"path": path.split("."), "kind": kind, "unsafe": False,
                 "partial": False, "module": "PNP.PureTest"}, **kwargs)


class AllDeclarations(unittest.TestCase):
    def setUp(self):
        self.rows = [row("PNP.Pure.test", "thm"), row("x"),
                     row("x._unsafe_rec", partial=True),
                     row("z.ctorIdx"), row("z.ctorIdx._impl", unsafe=True)]
        self.src = {"sources": {"PNP/PureTest.lean": "hash"}, "project_declarations": 5}

    def test_disjoint_census(self):
        safe, helpers, summary = ea.check_roster(self.rows, self.src)
        self.assertEqual(summary["helpers"], {"unsafe": 1, "partial": 1})
        self.assertEqual(summary["safe_kinds"], {"thm": 1, "def": 2})
        first = {("PNP", "Pure", "test"): "thm"}
        actual = {**safe, ("external",): "types"}
        self.assertEqual(ea.cross_check(safe, helpers, actual, first, ["PNP.Pure.test"]), 1)
        for edited in (first, {**safe, ("x",): "thm"}, {**safe, **helpers}):
            with self.assertRaises(ValueError):
                ea.cross_check(safe, helpers, edited, first, ["PNP.Pure.test"])
        with self.assertRaises(ValueError):
            ea.cross_check(safe, helpers, safe, first, ["x"])

    def test_reject_unsound_exclusions(self):
        for edit in ({"kind": "opaque"}, {"kind": "axiom"}, {"module": "Other"},
                     {"path": ["x"]}, {"partial": 1}, {"unsafe": True},
                     {"kind": "thm", "partial": True}, {"path": ["no", "_unsafe_rec"]},
                     {"path": ["x", "tmp"]}, {"path": ["x", True]}):
            rows = [*self.rows[:2], dict(self.rows[2], **edit), *self.rows[3:]]
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                ea.check_roster(rows, self.src)
        with self.assertRaises(ValueError):
            ea.check_roster(self.rows[:-1], self.src)

    def test_name_parts(self):
        with tempfile.TemporaryDirectory() as tmp:
            graph = Path(tmp) / "dump"
            records = [{"in": 1, "str": {"str": "7", "pre": 0}},
                       {"in": 2, "num": {"i": 7, "pre": 0}},
                       {"def": {"name": 1}}, {"thm": {"name": 2}}]
            graph.write_text("".join(json.dumps(r) + "\n" for r in records))
            self.assertEqual(ea.declared(graph), {("7",): "def", (7,): "thm"})
            with graph.open("a") as out:
                out.write(json.dumps(records[-1]) + "\n")
            with self.assertRaises(ValueError):
                ea.declared(graph)

    def test_six_graph_archive(self):
        base = portable.PortableChecks()
        base.setUp()
        files = base.files
        rows = self.rows[:3]
        _, _, extra = ea.check_roster(rows, base.report["isolated"])
        scripts = {name: pp.sha(b"extra") for name in ea.SCRIPTS}
        files.update({name: b"extra" for name in scripts})
        target = "graphs/project/"
        files[target + "roster.json"] = raw = pp.encoded(rows)
        extra.update(audit_scripts=scripts, source_report_sha256=pp.sha(files["report.json"]),
                     roster_sha256=pp.sha(raw), exact_prefix=True)
        for fmt in pp.FORMATS:
            name = target + fmt + ".jsonl"
            files[name] = content = files["graphs/isolated/" + fmt + ".jsonl"] + b"more"
            files[target + fmt + ".nanoda.json"] = pp.nanoda_config(name)
            extra[fmt] = {**base.report["isolated"][fmt], "sha256": pp.sha(content)}
        files[target + "report.json"] = pp.encoded(extra)
        self.assertEqual(len(pp.labels(pp.verify_members(files))), 3)
        for change in ({"exact_prefix": False}, {"source_report_sha256": "wrong"},
                       {"safe_declarations": 3}, {"roster_sha256": "wrong"}, {"audit_scripts": {}}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                pp.verify_members({**files, target + "report.json": pp.encoded({**extra, **change})})
        for name in (*ea.SCRIPTS, target + "direct.jsonl", target + "constructors.nanoda.json"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                pp.verify_members({**files, name: b"changed"})
