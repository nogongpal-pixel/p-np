"""Package or recheck the proof terms from an audited two-build Lean run.

Run build from a full checkout. Run check inside an unpacked proof archive.
Neither mode installs skills or calls the network.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

if __package__:
    from . import kernel_check as kc
else:
    import kernel_check as kc

ROOT = kc.ROOT
SCRIPTS = {"tools/" + name for name in (
    "kernel_check.py", "verify.py", "pure_sources.py", "unary_export.py", "PureAudit.lean"
)}
BUILD_PATHS = ("full", "isolated")
FORMATS = ("direct", "constructors")
NOTES = """# Lean proof terms and isolated sources

This is a proof archive for the conditional P versus NP research in
https://github.com/nogongpal-pixel/p-np . It does not prove P different
from NP. The hypotheses in each theorem are part of what was checked.

The bundled PNP tree is the isolated version with Init imports. The full
checkout is needed only to regenerate the original two-build report.
The report contains both builds and the ordered list of theorem names.
No compiled objects, toolchain installers, skills or credentials are included.

Check the archive digest against the one supplied separately before
running any included code. To inspect just the constructor graph, run
these commands here with the pinned Lean tools and Nanoda on PATH.

    leanchecker --from-export graphs/isolated/constructors.jsonl
    leanchecker-paranoid --from-export graphs/isolated/constructors.jsonl
    nanoda_bin graphs/isolated/constructors.nanoda.json

For both builds and both expressions of natural numbers, use Python
3.11 or later with the pinned Lean toolchain installed locally.

    python -B tools/proof_pack.py check

This checks all member hashes, rebuilds the constructor index from
each unmodified export and replays four theorem graphs. If present,
graphs/project also supplies the two graphs for every safe declaration
in the isolated project, a roster including executable-only helpers,
and the exact prefix checks linking them to the public theorem graphs.
Use the same commands for this six-graph archive. Add --compile
to recompile the Init-only sources with genInjectivity=false, audit
every new declaration and compare the newly exported proof graph.
Add --fresh to replay the safe declarations from its imports as well.

    python -B tools/proof_pack.py check --compile --fresh

Local files outside the archive manifest are not part of its claims.
The manifest detects accidental changes. It is not a signature.
"""


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode("utf-8")


def pieces(report):
    """Return the exact source and graph names allowed in the archive."""
    isolated = report["isolated"]
    roots = kc.check_roots(report["roots"])
    if (roots != sorted(roots) or isolated["public_pure_theorems"] != len(roots)
            or isolated["project_declarations"] < len(roots)
            or report["trust_level"] != 0 or report["permitted_axioms"] != []
            or isolated["axiom_dependencies"] != [] or isolated["genInjectivity"] is not False
            or "binder_comparison" not in isolated):
        raise ValueError("Expected a complete two-build audit with no permitted axioms")
    sources = set(isolated["sources"])
    required = {"PNP.lean", "PNP/Sparse.lean", "PNP/Transcript.lean"}
    if (not required < sources or set(report["audit_scripts"]) != SCRIPTS
            or any(not re.fullmatch(r"PNP/Pure[A-Za-z0-9_]+\.lean", f) for f in sources - required)):
        raise ValueError("Unexpected source set")
    graphs = {}
    for label in BUILD_PATHS:
        data = report if label == "full" else isolated
        for fmt in FORMATS:
            graph = data[fmt]
            if (graph["axiom_declarations"] != 0 or graph["declarations"] < len(roots)
                    or graph["meta"]["format"]["version"] != "3.1.0"):
                raise ValueError("Unexpected declaration audit")
            name = f"graphs/{label}/{fmt}.jsonl"
            graphs[name] = graph
    return sources, graphs


def nanoda_config(name):
    return encoded({
        "export_file_path": name, "permitted_axioms": [], "unpermitted_axiom_hard_error": True,
        "nat_extension": name.endswith("/direct.jsonl"), "string_extension": False,
        "pp_to_stdout": True, "print_success_message": True,
    })


def exporter():
    if __package__:
        from . import export_all
    else:
        import export_all
    return export_all


def extras(data):
    return {f"graphs/project/{fmt}.jsonl": data[fmt] for fmt in FORMATS}


def members(stage, project=None):
    raw = (stage / "report.json").read_bytes()
    report = json.loads(raw)
    sources, graphs = pieces(report)
    files = {"report.json": raw, "README.md": NOTES.encode("utf-8")}
    if project is not None:
        for name in ("roster.json", "report.json"):
            files["graphs/project/" + name] = (project / name).read_bytes()
        graphs.update(extras(json.loads(files["graphs/project/report.json"])))
        for file in exporter().SCRIPTS:
            files[file] = (ROOT / file).read_bytes()
    for name in sorted(SCRIPTS | {"tools/proof_pack.py", "lean-toolchain"}):
        files[name] = (ROOT / name).read_bytes()
    for name in sorted(sources):
        files[name] = (stage / "isolated/src" / name).read_bytes()
    for name in sorted(graphs):
        _, build, base = name.split("/")
        original = {"full": stage, "isolated": stage / "isolated", "project": project}[build]
        files[name] = (original / base).read_bytes()
        files[name.removesuffix(".jsonl") + ".nanoda.json"] = nanoda_config(name)
    verify_members(files)
    return files


def verify_members(files):
    report = json.loads(files["report.json"])
    sources, graphs = pieces(report)
    required = sources | SCRIPTS | {"tools/proof_pack.py", "lean-toolchain",
                                     "README.md", "report.json"} | set(graphs)
    hashes = {}
    if "project" in report:
        raise ValueError("Unexpected combined report")
    extra_name = "graphs/project/report.json"
    if extra_name in files:
        data = json.loads(files[extra_name])
        roster = "graphs/project/roster.json"
        if (set(data["audit_scripts"]) != exporter().SCRIPTS
                or data["source_report_sha256"] != sha(files["report.json"])
                or data["exact_prefix"] is not True):
            raise ValueError("Unexpected project report")
        _, _, summary = exporter().check_roster(json.loads(files[roster]), report["isolated"])
        if any(data[key] != val for key, val in summary.items()):
            raise ValueError("Unexpected project declaration census")
        for fmt in FORMATS:
            name = f"graphs/project/{fmt}.jsonl"
            if (data[fmt]["axiom_declarations"] != 0 or
                    not files[name].startswith(files[f"graphs/isolated/{fmt}.jsonl"])):
                raise ValueError("Expected a strict project audit with an exact prefix")
        graphs.update(extras(data))
        hashes.update({**data["audit_scripts"], roster: data["roster_sha256"]})
        required |= exporter().SCRIPTS | {extra_name, roster} | set(graphs)
        report["project"] = data
    for name in graphs:
        cfg = name.removesuffix(".jsonl") + ".nanoda.json"
        required.add(cfg)
        if files[cfg] != nanoda_config(name):
            raise ValueError(f"Nanoda policy mismatch for {name}")
    if set(files) != required:
        raise ValueError("Unexpected archive members")
    hashes = {**hashes, **report["isolated"]["sources"], **report["audit_scripts"],
              **{name: meta["sha256"] for name, meta in graphs.items()}}
    for name, expected in hashes.items():
        if sha(files[name]) != expected:
            raise ValueError(f"Audit digest mismatch for {name}")
    version = files["lean-toolchain"].decode("ascii").strip().split(":v")[-1]
    if any(meta["meta"]["lean"]["version"] != version for meta in graphs.values()):
        raise ValueError("Toolchain does not match the proof graphs")
    return report


def pack(stage, project=None):
    files = members(stage, project)
    index = {name: sha(data) for name, data in files.items()}
    files["manifest.json"] = encoded(index)
    output = stage.parent / ("pnp-pure-" + sha(files["manifest.json"])[:16] + ".zip")
    if not output.exists():
        with zipfile.ZipFile(output, "x") as archive:
            for name, data in sorted(files.items()):
                info = zipfile.ZipInfo(name)
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(output) as archive:
        if archive.namelist() != sorted(files) or any(archive.read(f) != data for f, data in files.items()):
            raise ValueError("ZIP contents differ from audited inputs")
    print(output.relative_to(ROOT))
    print("SHA-256", kc.digest(output))
    return output


def read_manifest(base):
    index = json.loads((base / "manifest.json").read_bytes())
    if not isinstance(index, dict) or len(index) > 4096:
        raise ValueError("Unexpected archive manifest")
    files = {}
    for name, digest in index.items():
        if not re.fullmatch(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*", name):
            raise ValueError("Invalid archive member")
        path = base / name
        if ".." in name.split("/") or path.resolve() != path or not path.is_file():
            raise ValueError("Invalid path or missing file")
        data = path.read_bytes()
        if sha(data) != digest:
            raise ValueError(f"Manifest digest mismatch for {name}")
        files[name] = data
    return verify_members(files)


def labels(report):
    return BUILD_PATHS + (("project",) if "project" in report else ())


def recheck(stage, report, version):
    """Recreate constructor graphs, then independently check every pair."""
    for label in labels(report):
        stored = report if label == "full" else report[label]
        old = ROOT / "graphs" / label
        fresh = stage / label
        fresh.mkdir()
        direct = fresh / "direct.jsonl"
        direct.write_bytes((old / direct.name).read_bytes())
        constructors = fresh / "constructors.jsonl"
        result = kc.translate(direct, constructors)
        if result != stored["rewrite"] or constructors.read_bytes() != (old / constructors.name).read_bytes():
            raise ValueError(f"{label} constructor reconstruction differs")
        for fmt in FORMATS:
            graph = fresh / (fmt + ".jsonl")
            actual = kc.check_graph(graph, report["roots"], version, os.environ, fmt == "constructors")
            if actual != stored[fmt]:
                raise ValueError(f"{label} {fmt} differs from recorded results")
    result = kc.compare_binders(stage / "full/direct.jsonl", stage / "isolated/direct.jsonl")
    if result != report["isolated"]["binder_comparison"]:
        raise ValueError("Unexpected build comparison")
    if "project" in report:
        dest = stage / "project"
        (dest / "roster.json").write_bytes((ROOT / "graphs/project/roster.json").read_bytes())
        summary = exporter().check_extension(dest, stage / "isolated", report)
        if any(report["project"][key] != val for key, val in summary.items()):
            raise ValueError("Unexpected graph coverage")


def rebuild(stage, report, version, fresh):
    old = report["isolated"]
    build = stage / "lib"
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1")
    order = kc.source_order()
    if {path.as_posix() for _, path in order} != set(old["sources"]):
        raise ValueError("Lean source set differs from the isolated build")
    sources = kc.compile_clean(env, build, order, ROOT)
    audit = kc.invoke("lean", "-t", "0", "tools/PureAudit.lean", env=env)
    names, count = kc.audit_isolated(audit, order)
    if (sources != old["sources"] or names != report["roots"] or count != old["project_declarations"]):
        raise ValueError("Isolated declaration census changed")
    result = kc.graph_pair(stage, names, version, env)
    for fmt in FORMATS:
        if result[fmt] != old[fmt]:
            raise ValueError(f"Recompiled {fmt} differs from recorded results")
    if "project" in report:
        project = exporter().export(stage / "rebuilt", stage, report, version, env)
        if any(report["project"][key] != val for key, val in project.items()):
            raise ValueError("Recompiled project export differs from recorded results")
    if fresh:
        args = argparse.Namespace(fresh=True, lean4lean=None)
        kc.replay(args, {}, env, order)
    kc.unchanged(sources)
    print(f"Recompiled {count} declarations with no axiom dependencies")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    opts = parser.add_subparsers(dest="mode", required=True)
    make = opts.add_parser("build", help="package the output directory of kernel_check.py --complete")
    make.add_argument("run", type=Path)
    make.add_argument("--project", type=Path, help="also package the extension from export_all.py")
    check = opts.add_parser("check", help="verify an unpacked archive")
    check.add_argument("--compile", action="store_true")
    check.add_argument("--fresh", action="store_true")
    args = parser.parse_args()
    os.chdir(ROOT)
    work = ROOT / ".work"
    if work.resolve() != work:
        raise ValueError("Refusing linked work directory")
    if args.mode == "build":
        run = args.run.resolve()
        if run.parent != work or not run.name.startswith("kernel-"):
            raise ValueError("Provide an audited .work/kernel-* directory")
        project = args.project.resolve() if args.project else None
        if project and (project.parent.parent != work or not project.parent.name.startswith("all-")
                        or project.name != "project"):
            raise ValueError("Provide a .work/all-*/project directory")
        pack(run, project)
        return
    report = read_manifest(ROOT)
    version = kc.setup_lean()
    work.mkdir(exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix="replay-", dir=work))
    recheck(stage, report, version)
    if args.compile or args.fresh:
        rebuild(stage, report, version, args.fresh)
    read_manifest(ROOT)
    print(f"Verified {2 * len(labels(report))} graphs for {len(report['roots'])} public theorem roots")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, StopIteration, zipfile.BadZipFile,
            subprocess.SubprocessError) as e:
        raise SystemExit(str(e)) from e
