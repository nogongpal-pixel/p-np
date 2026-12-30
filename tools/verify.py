"""Offline project checks. Run after tools/skills.py restore and Lean setup."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
SKILLS = Path(".agents/skills")
STATE = SKILLS / "research-state/scripts/research_state.py"
VALIDATOR = SKILLS / "computation-audit/scripts/validate_manifest.py"
EXPERIMENT = "research/experiments/finite.py"
RESULT = "research/runs/finite-02/stdout.txt"
BLOCKED_LEAN = re.compile(r"\b(sorry|admit|axiom|unsafe|sorryAx|native_decide)\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, capture=False, timeout=300):
    cmd = [str(arg) for arg in args]
    print("+", " ".join([Path(cmd[0]).name, *cmd[1:]]), flush=True)
    result = subprocess.run(cmd, cwd=ROOT, check=False, timeout=timeout,
                            stdout=subprocess.PIPE if capture else None)
    if result.returncode:
        if capture:
            print(result.stdout.decode("utf-8", errors="replace"), file=sys.stderr)
        raise subprocess.CalledProcessError(result.returncode, cmd)
    if capture:
        return result.stdout.decode("utf-8")


def python(*args, **options):
    return run(sys.executable, "-B", *args, **options)


def scan():
    """Conservative source and link lint, including Markdown files in the notes."""
    inputs = [Path("PNP.lean"), *sorted(Path("PNP").rglob("*.lean"))]
    imported = set(Path("PNP.lean").read_text(encoding="utf-8").splitlines())
    for src in inputs:
        if src != inputs[0]:
            name = ".".join(src.with_suffix("").parts)
            if f"import {name}" not in imported:
                raise ValueError(f"{name} is missing from PNP.lean")
        code = src.read_text(encoding="utf-8")
        if bad := BLOCKED_LEAN.search(code):
            raise ValueError(f"Inspect {bad[0]!r} in {src}")
    docs = [*Path(".").glob("*.md"), *Path("verification").rglob("*.md"), *Path("harness").rglob("*.md"),
            *Path("research").rglob("*.md")]
    count = 0
    for doc in docs:
        content = doc.read_text(encoding="utf-8")
        for ref in re.findall(r"\[[^]\n]*\]\(([^()\n]+)\)", content):
            url = urlsplit(ref)
            if url.scheme or url.netloc or not url.path:
                continue
            dest = (doc.parent / unquote(url.path)).resolve()
            if not dest.is_relative_to(ROOT) or not dest.exists():
                raise ValueError(f"Missing or external local link in {doc}: {ref}")
            count += 1
    print(f"{len(inputs)} Lean files, {len(docs)} Markdown files, {count} local links checked.")


def setup_lean():
    toolchain = Path("lean-toolchain").read_text(encoding="utf-8").strip()
    name = toolchain.replace("/", "--").replace(":", "---")
    home = Path(os.getenv("ELAN_HOME") or Path.home() / ".elan")
    bin_dir = home / "toolchains" / name / "bin"
    for entry in (home / "bin", bin_dir):
        if entry.is_dir():
            os.environ["PATH"] = str(entry) + os.pathsep + os.environ.get("PATH", "")
    if not shutil.which("lake") or not shutil.which("lean"):
        raise ValueError(f"Install the Lean toolchain {toolchain} with Lake.")
    version = run("lean", "--version", capture=True)
    pinned = toolchain.split(":v")[-1]
    if f"version {pinned}," not in version and f"version {pinned} " not in version:
        raise ValueError(f"Expected {pinned}, got {version.strip()}")
    print(version.strip())
    return pinned


def lean_check():
    setup_lean()
    run("lake", "build")
    # Re-query the imported declarations so a cached build is checked too.
    names = []
    for src in sorted(Path("PNP").rglob("*.lean")):
        names += re.findall(r"^#print axioms ([\w.]+)$", src.read_text(encoding="utf-8"), re.M)
    if not names:
        raise ValueError("No axiom checks found")
    text = "import PNP\nopen PNP PNP.Sparse PNP.Path PNP.Bands\n"
    text += "".join(f"#print axioms {name}\n" for name in names)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=text.encode(),
                            stdout=subprocess.PIPE, timeout=120, check=False)
    report = result.stdout.decode("utf-8")
    print(report.rstrip())
    reports = re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])", report)
    if result.returncode or len(reports) != len(names):
        raise ValueError("Incomplete Lean axiom report")
    for name, (actual, status) in zip(names, reports):
        if actual != name and not actual.endswith("." + name):
            raise ValueError(f"Expected a report for {name}, got {actual}")
        if actual.startswith("PNP.Pure.") and status != "does not depend on any axioms":
            raise ValueError(f"Unexpected axiom in {actual}: {status}")
    for term in re.findall(r"depends on axioms: \[([^\]]*)\]", report):
        if extras := {a.strip() for a in term.split(",")} - ALLOWED:
            raise ValueError(f"Unexpected axioms: {sorted(extras)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also rerun the exact enumeration")
    args = parser.parse_args()
    os.chdir(ROOT)
    os.environ.update(PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    python("tools/skills.py", "check")
    scan()
    python("-m", "unittest", "discover", "-s", "tests", "-v")
    lean_check()
    for manifest in sorted(Path("research/runs").glob("*/manifest.json")):
        python(VALIDATOR, manifest, "--root", ".")
    if args.full:
        output = json.loads(python(EXPERIMENT, capture=True, timeout=180))
        if output != json.loads(Path(RESULT).read_bytes()):
            raise ValueError("Enumeration does not match the recorded JSON")
        print("Finite enumeration reproduced.")
    summary = json.loads(python(STATE, "--root", ".", "--json", "check",
                                "--summary", "--full", capture=True))
    print(json.dumps(summary, indent=2))
    if summary["issue_count"]:
        raise ValueError("Research ledger issues require attention")
    run("git", "diff", "--check")
    run("git", "diff", "--cached", "--check")
    print("Verification completed. Mathematical reviews remain a separate judgment.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as err:
        raise SystemExit(str(err)) from err
