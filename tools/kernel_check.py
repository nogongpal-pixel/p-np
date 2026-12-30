"""Recheck a named theorem set from a clean Lean build and two exported graphs."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if __package__:
    from .pure_sources import compare_binders, isolate
    from .unary_export import decode_name, translate
    from .verify import ROOT, scan, setup_lean
else:
    from pure_sources import compare_binders, isolate
    from unary_export import decode_name, translate
    from verify import ROOT, scan, setup_lean


SCRIPTS = {"tools/" + name for name in (
    "kernel_check.py", "verify.py", "pure_sources.py", "unary_export.py",
    "PureAudit.lean", "ExportRoots.lean"
)}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def invoke(*args, env, stdout=None, timeout=300):
    stream = stdout if stdout is not None else subprocess.PIPE
    p = subprocess.run([str(x) for x in args], cwd=ROOT, env=env, timeout=timeout,
                       stdout=stream, stderr=subprocess.PIPE)
    if p.returncode or p.stderr.strip():
        output = (p.stdout or b"") + p.stderr
        raise ValueError(f"{args[0]} returned {p.returncode}\n{output.decode('utf-8', 'replace')[-3000:]}")
    return (p.stdout or b"").decode("utf-8").strip()


def read_roots(path):
    roots = json.loads(path.read_bytes())["roots"]
    return check_roots(roots)


def check_roots(roots):
    if (not isinstance(roots, list) or not roots or
            any(not isinstance(x, str) or not re.fullmatch(
                r"PNP\.Pure(?:\.[a-zA-Z_][a-zA-Z0-9_]*)+", x) for x in roots) or
            len(set(roots)) != len(roots)):
        raise ValueError("Provide distinct, fully qualified PNP.Pure theorem names")
    return roots


def source_order():
    seen = set()
    result = []

    def visit(mod):
        if mod in seen:
            return
        seen.add(mod)
        src = Path(*mod.split(".")).with_suffix(".lean")
        for other in re.findall(r"^import (PNP(?:\.\w+)*)$", src.read_text(encoding="utf-8"), re.M):
            visit(other)
        result.append((mod, src))

    visit("PNP")
    if set(src for _, src in result) != {Path("PNP.lean"), *Path("PNP").rglob("*.lean")}:
        raise ValueError("Unreachable Lean module")
    return result


def compile_clean(env, build, order, reduced_root=None):
    sources = {}
    flags = ("-DgenInjectivity=false", f"--root={reduced_root}") if reduced_root else ()
    for mod, src in order:
        source = reduced_root / src if reduced_root else src
        dest = build / src.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        sources[src.as_posix()] = digest(source)
        print("Checking", mod, flush=True)
        msg = invoke("lean", "-t", "0", *flags, "-o", dest, source, env=env)
        if "warning:" in msg or "error:" in msg or not dest.is_file():
            raise ValueError(f"{src}\n{msg}")
    return sources


def inspect_export(path, roots, version, unary=False):
    """Require actual theorem bodies and reject non-proof dependencies."""
    names, found, literals = {0: ""}, set(), set()
    count = 0
    with path.open("rb") as graph:
        meta = json.loads(next(graph))["meta"]
        if meta["lean"]["version"] != version or meta["format"]["version"] != "3.1.0":
            raise ValueError(f"Wrong Lean or export version: {meta}")
        for line in graph:
            row = json.loads(line)
            if "in" in row:
                names[row["in"]] = decode_name(row, names)
            elif "ie" in row:
                if "natVal" in row:
                    literals.add(int(row["natVal"]))
                if "strVal" in row:
                    raise ValueError("Unexpected string literal")
            elif "il" in row:
                continue
            elif "inductive" in row:
                for group in ("types", "ctors", "recs"):
                    for decl in row["inductive"][group]:
                        if decl["isUnsafe"]:
                            raise ValueError("Unsafe inductive declaration")
                        count += 1
            elif "thm" in row:
                thm = row["thm"]
                if not isinstance(thm.get("value"), int):
                    raise ValueError("Theorem without proof term")
                name = names[thm["name"]]
                if name in roots:
                    if name in found:
                        raise ValueError(f"Duplicate theorem: {name}")
                    found.add(name)
                count += 1
            elif "def" in row and row["def"]["safety"] == "safe":
                count += 1
            else:
                raise ValueError(f"Disallowed declaration or record: {list(row)}")
    if missing := set(roots) - found:
        raise ValueError(f"Theorem bodies missing: {sorted(missing)}")
    if unary and literals:
        raise ValueError("Constructor check still contains literals")
    return dict(sha256=digest(path), declarations=count, meta=meta,
                natural_literals=sorted(literals), axiom_declarations=0)


def check_graph(path, roots, version, env, unary=False):
    result = inspect_export(path, roots, version, unary)
    config = {"export_file_path": path.relative_to(ROOT).as_posix(),
              "permitted_axioms": [], "unpermitted_axiom_hard_error": True,
              "nat_extension": not unary, "string_extension": False,
              "pp_to_stdout": True, "print_success_message": True}
    config_file = path.with_suffix(".nanoda.json")
    config_file.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    for checker in ("leanchecker", "leanchecker-paranoid"):
        msg = invoke(checker, "--from-export", path, env=env)
        if msg != "Lean default kernel accepts the solution":
            raise ValueError(f"{checker} did not accept proof graph: {msg}")
        result[checker] = msg
    msg = invoke("nanoda_bin", config_file, env=env)
    if msg != f"Checked {result['declarations']} declarations with no errors":
        raise ValueError(f"Nanoda returned {msg}")
    result["nanoda"] = msg
    print(f"{path.name}  {msg}. No axiom declarations.", flush=True)
    return result


def export_roots(stage, roots, env):
    """Keep theorem selection independent of the host command-line limit."""
    selected = stage / "roots.txt"
    names = "\n".join(check_roots(roots)).encode("ascii")
    with selected.open("xb") as out:
        out.write(names)
    original = stage / "direct.jsonl"
    with original.open("xb") as out:
        invoke("lean", "-t", "0", "--run", "tools/ExportRoots.lean", selected,
               env=env, stdout=out)
    if selected.read_bytes() != names:
        raise ValueError("Theorem selection changed during export")
    return original


def graph_pair(stage, roots, version, env):
    original = export_roots(stage, roots, env)
    unary = stage / "constructors.jsonl"
    data = {"direct": check_graph(original, roots, version, env)}
    data["rewrite"] = translate(original, unary)
    data["constructors"] = check_graph(unary, roots, version, env, unary=True)
    return data


def replay(args, data, env, order):
    if args.fresh:
        print("Replaying all imports into the empty Lean environment", flush=True)
        msg = invoke("leanchecker", "--fresh", "--verbose", "PNP", env=env, timeout=2400)
        if msg != "replaying PNP with --fresh":
            raise ValueError(f"Unexpected full import check: {msg}")
        data["all_imports"] = {"command": "leanchecker --fresh --verbose PNP", "exit": 0}
    if args.lean4lean:
        data["lean4lean"] = {}
        for mod, _ in order:
            if mod == "PNP":  # umbrella import file, checked by Lean above
                continue
            print("Lean4Lean", mod, flush=True)
            msg = invoke(args.lean4lean.resolve(), mod, env=env, timeout=900)
            if not re.fullmatch(r"checked [1-9][0-9]* declarations", msg):
                raise ValueError(f"Unexpected Lean4Lean response: {msg}")
            data["lean4lean"][mod] = msg


def unchanged(sources, root=ROOT):
    for src, hashed in sources.items():
        if digest(root / src) != hashed:
            raise ValueError(f"Source changed while checking: {src}")


def audit_isolated(text, order):
    lines = text.splitlines()
    if not lines or not re.fullmatch(r"Checked [1-9][0-9]*", lines[0]):
        raise ValueError("Missing declaration audit")
    roots = check_roots(lines[1:])
    if roots != sorted(roots):
        raise ValueError("Inconsistent theorem ordering")
    expected = set()
    for mod, file in order:
        if mod.startswith("PNP.Pure"):
            expected.update(re.findall(r"^#print axioms ([\w.]+)$", file.read_text(encoding="utf-8"), re.M))
    if not expected or expected.difference(roots):
        raise ValueError(f"Missing project theorems: {sorted(expected.difference(roots))}")
    return roots, int(lines[0].split()[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--targets", type=Path, help="restrict to a named list instead of the full audit")
    parser.add_argument("--complete", action="store_true", help="require the entire isolated census")
    parser.add_argument("--fresh", action="store_true", help="also replay all imports of PNP")
    parser.add_argument("--lean4lean", type=Path, help="also run this compatible Lean4Lean executable")
    args = parser.parse_args()
    os.chdir(ROOT)
    version = setup_lean()
    scan()
    roots = read_roots(args.targets) if args.targets else None
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    if work.resolve() != work:
        raise ValueError("Refusing linked output directory")
    stage = Path(tempfile.mkdtemp(prefix="kernel-", dir=work))
    print("Output", stage.relative_to(ROOT), flush=True)
    order = source_order()
    before = {src.as_posix(): digest(src) for _, src in order}
    scripts = {file: digest(ROOT / file) for file in sorted(SCRIPTS)}
    isolated = None
    if args.complete or roots is None:
        prefix = stage / "isolated"
        prefix.mkdir()
        src = prefix / "src"
        reduced = isolate(order, src)
        local = dict(os.environ, LEAN_PATH=str(prefix / "lib"), LEAN_NUM_THREADS="1")
        print("Isolated build with Init and genInjectivity disabled", flush=True)
        kept = compile_clean(local, prefix / "lib", reduced, src)
        census = invoke("lean", "-t", "0", "tools/PureAudit.lean", env=local)
        names, count = audit_isolated(census, reduced)
        if roots is not None and roots != names:
            raise ValueError("Named targets differ from the complete sorted census")
        roots = names
        isolated = {"sources": kept, "genInjectivity": False, "project_declarations": count,
                    "axiom_dependencies": [], "public_pure_theorems": len(names)}
        print(f"Zero axiom dependencies across {count} isolated project declarations", flush=True)
        isolated.update(graph_pair(prefix, roots, version, local))
    build = stage / "lib"
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1")
    print("Full source build", flush=True)
    sources = compile_clean(env, build, order)
    data = {"roots": roots, "sources": sources, "trust_level": 0, "permitted_axioms": [],
            "audit_scripts": scripts, **graph_pair(stage, roots, version, env)}
    if isolated is not None:
        isolated["binder_comparison"] = compare_binders(stage / "direct.jsonl", prefix / "direct.jsonl")
        data["isolated"] = isolated
        print("Matched the two raw graphs up to binder names", flush=True)
        replay(args, isolated, local, reduced)
        unchanged(kept, src)
    replay(args, data, env, order)
    unchanged(before)
    unchanged(scripts)
    if before != sources or order != source_order():
        raise ValueError("The source set changed while checking")
    if args.targets and roots != read_roots(args.targets):
        raise ValueError("Target list changed while checking")
    report = stage / "report.json"
    report.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"{len(roots)} theorem roots checked. See {report.relative_to(ROOT)}.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, StopIteration, subprocess.SubprocessError) as e:
        raise SystemExit(str(e)) from e
