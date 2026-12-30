"""Archive policy, manifest and digest checks without any external dependencies."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

from tools import proof_pack as pp


class PortableChecks(unittest.TestCase):
    def setUp(self):
        self.files = {"README.md": b"read", "lean-toolchain": b"leanprover/lean4:v4.36.0",
                      "tools/proof_pack.py": b"pack"}
        scripts = {name: pp.sha(b"audit") for name in pp.SCRIPTS}
        src = {name: pp.sha(b"lean") for name in (
            "PNP.lean", "PNP/Sparse.lean", "PNP/Transcript.lean", "PNP/PureTest.lean")}
        self.files.update({name: b"audit" for name in scripts})
        self.files.update({name: b"lean" for name in src})
        self.report = {"roots": ["PNP.Pure.test"], "permitted_axioms": [], "trust_level": 0,
                       "audit_scripts": scripts, "isolated": {
                           "sources": src, "public_pure_theorems": 1, "project_declarations": 3,
                           "axiom_dependencies": [], "genInjectivity": False, "binder_comparison": {}}}
        for label in pp.BUILD_PATHS:
            section = self.report if label == "full" else self.report["isolated"]
            for fmt in pp.FORMATS:
                base = f"graphs/{label}/{fmt}"
                name = base + ".jsonl"
                self.files[name] = base.encode()
                self.files[base + ".nanoda.json"] = pp.nanoda_config(name)
                section[fmt] = {"sha256": pp.sha(self.files[name]), "declarations": 4,
                                "axiom_declarations": 0, "meta": {
                                    "format": {"version": "3.1.0"}, "lean": {"version": "4.36.0"}}}
        self.files["report.json"] = pp.encoded(self.report)

    def test_checksums_and_policy(self):
        self.assertEqual(pp.verify_members(self.files), self.report)
        for name in ("PNP/PureTest.lean", "tools/kernel_check.py", "graphs/full/direct.jsonl",
                     "graphs/isolated/constructors.jsonl", "graphs/full/constructors.nanoda.json",
                     "lean-toolchain", "extra"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                pp.verify_members({**self.files, name: b"changed"})
        for name, data in self.files.items():
            if name.endswith(".nanoda.json"):
                config = json.loads(data)
                self.assertEqual(config["permitted_axioms"], [])
                self.assertIs(config["unpermitted_axiom_hard_error"], True)
                self.assertEqual(config["nat_extension"], "direct" in name)
                self.assertIs(config["string_extension"], False)

    def test_unknown_or_partial_proof_set(self):
        for key, value in (("public_pure_theorems", 2), ("axiom_dependencies", ["propext"]),
                           ("genInjectivity", True), ("project_declarations", 0),
                           ("sources", {**self.report["isolated"]["sources"], "../bad": "digest"})):
            r = copy.deepcopy(self.report)
            r["isolated"][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                pp.pieces(r)
        for key, value in (("permitted_axioms", ["propext"]), ("trust_level", 1)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                pp.pieces({**self.report, key: value})

    def test_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            for name, raw in self.files.items():
                path = base / name
                path.parent.mkdir(exist_ok=True, parents=True)
                path.write_bytes(raw)
            manifest = base / "manifest.json"
            items = {name: pp.sha(data) for name, data in self.files.items()}
            manifest.write_bytes(pp.encoded(items))
            self.assertEqual(pp.read_manifest(base), self.report)
            (base / "PNP.lean").write_bytes(b"modified")
            with self.assertRaisesRegex(ValueError, "digest mismatch"):
                pp.read_manifest(base)
            for name in ("../other", "/absolute", "Z:/outside", "a\\b", "missing"):
                manifest.write_bytes(pp.encoded({name: pp.sha(b"")}))
                with self.subTest(name=name), self.assertRaises(ValueError):
                    pp.read_manifest(base)
