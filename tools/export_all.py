"""Export and replay every safe declaration from the isolated PNP build.

The ordinary theorem graph is an exact prefix of this graph. Record each
compiler helper too, but never use partial or unsafe definitions in proofs.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import tempfile

if __package__:
    from . import kernel_check as kc
else:
    import kernel_check as kc

ROOT = kc.ROOT
SCRIPTS = {"tools/export_all.py", "tools/ExportProject.lean"}
KINDS = ("thm", "def", "types", "ctors", "recs")


def check_roster(rows, isolated):
    """Classify project declarations by full Lean Name and module."""
    modules = {s.removesuffix(".lean").replace("/", ".") for s in isolated["sources"]}
    if not isinstance(rows, list) or len(rows) != isolated["project_declarations"]:
        raise ValueError("Roster size differs from the independently counted total")
    safe, helpers, modules_by_name, counts = {}, {}, {}, Counter()
    for row in rows:
        path = tuple(row["path"])
        module, kind = row["module"], row["kind"]
        if (set(row) != {"path", "module", "kind", "unsafe", "partial"}
                or not path or path in modules_by_name or module not in modules
                or any(type(x) is not str and not (type(x) is int and x >= 0) for x in path)
                or kind not in KINDS or type(row["unsafe"]) is not bool
                or type(row["partial"]) is not bool):
            raise ValueError(f"Unexpected roster entry {row}")
        modules_by_name[path] = module
        if not row["partial"] and not row["unsafe"]:
            safe[path] = kind
            counts[kind] += 1
        elif row["partial"] and not row["unsafe"] and kind == "def" and path[-1] == "_unsafe_rec":
            helpers[path] = "partial"
        elif row["unsafe"] and not row["partial"] and kind == "def" and path[-2:] == ("ctorIdx", "_impl"):
            helpers[path] = "unsafe"
        else:
            raise ValueError(f"Unexpected executable-only entry {row}")
    for key in helpers:
        if safe.get(key[:-1]) != "def" or modules_by_name[key[:-1]] != modules_by_name[key]:
            raise ValueError(f"No safe parent in the same module for {key}")
    return safe, helpers, dict(project_declarations=len(rows), safe_declarations=len(safe),
                               safe_kinds=dict(counts), helpers=dict(Counter(helpers.values())),
                               by_module=dict(Counter(modules_by_name.values())))


def declared(path):
    """Keep string and numeral path components distinct, including private names."""
    names, decls, seen = {0: ()}, {}, set()
    with path.open("rb") as stream:
        for line in stream:
            entry = json.loads(line)
            if "in" in entry:
                i = entry["in"]
                if type(i) is not int or i != len(names):
                    raise ValueError("Out-of-sequence name index")
                if "str" in entry:
                    obj = entry["str"]
                    tail = obj["str"]
                    if type(tail) is not str:
                        raise ValueError("Invalid name string")
                else:
                    obj = entry["num"]
                    tail = obj["i"]
                    if type(tail) is not int or tail < 0:
                        raise ValueError("Invalid name numeral")
                key = names[obj["pre"]] + (tail,)
                if key in seen:
                    raise ValueError("Duplicated name")
                names[i] = key
                seen.add(key)
            for kind in KINDS:
                items = ([entry[kind]] if kind in entry else
                         entry["inductive"][kind] if "inductive" in entry and kind in KINDS[2:] else ())
                for item in items:
                    name = names[item["name"]]
                    if not name or name in decls:
                        raise ValueError(f"Duplicate or anonymous declaration {name}")
                    decls[name] = kind
    return decls


def cross_check(safe, helpers, enlarged, direct, roots):
    for name in roots:
        if safe.get(tuple(name.split("."))) != "thm":
            raise ValueError(f"Missing project theorem {name}")
    if enlarged.keys() & helpers.keys() or direct.keys() & helpers.keys():
        raise ValueError("Compiler helper appears in a proof graph")
    if any(enlarged.get(name) != kind for name, kind in safe.items()):
        raise ValueError("Incomplete export of the safe project")
    if any(enlarged.get(name) != kind for name, kind in direct.items()):
        raise ValueError("Theorem graph is not contained in project graph")
    return len(direct.keys() & safe.keys())


def check_extension(stage, public, report):
    isolated = report["isolated"]
    safe, helpers, summary = check_roster(json.loads((stage / "roster.json").read_bytes()), isolated)
    main, extended = None, None
    for fmt in ("direct", "constructors"):
        prefix = public / (fmt + ".jsonl")
        large = stage / prefix.name
        if kc.digest(prefix) != isolated[fmt]["sha256"] or not large.read_bytes().startswith(prefix.read_bytes()):
            raise ValueError(f"{fmt} does not extend the audited theorem graph byte for byte")
        old, new = declared(prefix), declared(large)
        if main is not None and (main != old or extended != new):
            raise ValueError("Constructor expansion changed the declared names or kinds")
        main, extended = old, new
        summary["public_graph_project_declarations"] = cross_check(safe, helpers, new, old, report["roots"])
    return dict(summary, exact_prefix=True, roster_sha256=kc.digest(stage / "roster.json"))


def export(stage, public, report, version, env):
    stage.mkdir()
    original = stage / "direct.jsonl"
    unary = stage / "constructors.jsonl"
    with original.open("xb") as out:
        kc.invoke("lean", "-t", "0", "--run", "tools/ExportProject.lean", stage / "roster.json",
                  stdout=out, env=env)
    data = {"direct": kc.check_graph(original, report["roots"], version, env)}
    data["rewrite"] = kc.translate(original, unary)
    data["constructors"] = kc.check_graph(unary, report["roots"], version, env, unary=True)
    data.update(check_extension(stage, public, report))
    if data["direct"]["declarations"] != data["constructors"]["declarations"]:
        raise ValueError("Inconsistent declaration counts")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="a completed .work/kernel-* directory")
    args = parser.parse_args()
    os.chdir(ROOT)
    work = ROOT / ".work"
    run = args.run.resolve()
    if work.resolve() != work or run.parent != work or not run.name.startswith("kernel-"):
        raise ValueError("Provide a local, completed .work/kernel-* directory")
    path = run / "report.json"
    base_hash = kc.digest(path)
    report = json.loads(path.read_bytes())
    isolated = report["isolated"]
    if (report["trust_level"] != 0 or report["permitted_axioms"] or isolated["axiom_dependencies"]
            or isolated["genInjectivity"] is not False):
        raise ValueError("Expected a complete isolated kernel report")
    public = run / "isolated"
    source = public / "src"
    version = kc.setup_lean()
    scripts = {file: kc.digest(ROOT / file) for file in sorted(SCRIPTS)}
    kc.unchanged(report["audit_scripts"])
    kc.unchanged(isolated["sources"], source)
    env = dict(os.environ, LEAN_PATH=str(public / "lib"), LEAN_NUM_THREADS="1")
    order = [(f[:-5].replace("/", "."), source / f) for f in isolated["sources"]]
    audit = kc.invoke("lean", "-t", "0", "tools/PureAudit.lean", env=env)
    roots, count = kc.audit_isolated(audit, order)
    if roots != report["roots"] or count != isolated["project_declarations"]:
        raise ValueError("Isolated declaration census changed")
    stage = Path(tempfile.mkdtemp(prefix="all-", dir=work)) / "project"
    data = export(stage, public, report, version, env)
    kc.unchanged({**report["audit_scripts"], **scripts, path: base_hash})
    kc.unchanged(isolated["sources"], source)
    data.update(audit_scripts=scripts, source_report_sha256=base_hash)
    (stage / "report.json").write_text(json.dumps(data, indent=2, sort_keys=True) + "\n",
                                        encoding="utf-8", newline="\n")
    print("Extra audit", stage.relative_to(ROOT))
    print(f"{data['safe_declarations']} safe project declarations. Helpers {data['helpers']}.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, StopIteration, subprocess.SubprocessError) as e:
        raise SystemExit(str(e)) from e
