"""Restore an exact workspace-local skill set with Codex's official installer.

Runs no code from downloaded skills. The lock contains original upstream
directory names. lean-setup's published skill name is lean4-setup.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "harness" / "skills.lock.json"
TARGET = ROOT / ".agents" / "skills"
SOURCES = {"nidrissi/mathbox", "leanprover/skills", "affaan-m/ECC"}
EXTRAS = {".agents/skills/ecc-conventions", "pi/core/skills/ecc-council",
          "docs/zh-TW/skills/project-guidelines-example"}


def fingerprint(folder: Path) -> str:
    """Digest relative paths + SHA256 file digests, sorted by POSIX path."""
    h = hashlib.sha256()
    if folder.is_symlink() or not (folder / "SKILL.md").is_file():
        raise ValueError(f"Not a skill directory: {folder}")
    for file in sorted(folder.rglob("*"), key=lambda p: p.as_posix()):
        rel = file.relative_to(folder)
        if file.is_symlink() or getattr(file, "is_junction", lambda: False)():
            raise ValueError(f"Unexpected link: {file}")
        if file.is_dir() or ("__pycache__" in rel.parts and file.suffix == ".pyc"):
            continue
        if not file.is_file():
            raise ValueError(f"Not a regular file: {file}")
        h.update(rel.as_posix().encode("utf-8") + b"\0")
        h.update(hashlib.sha256(file.read_bytes()).digest())
    return h.hexdigest()


def read_lock() -> list[dict]:
    spec = json.loads(LOCK.read_text(encoding="utf-8"))
    sources = spec["sources"]
    if (spec["format"] != 1 or len(sources) != len(SOURCES)
            or {s["repo"] for s in sources} != SOURCES):
        raise ValueError("Unexpected skill source list")
    names = set()
    for source in sources:
        if not re.fullmatch(r"[0-9a-f]{40}", source["revision"]) or not source["paths"]:
            raise ValueError("Missing revision or skill list")
        for path, digest in source["paths"].items():
            if not (re.fullmatch("skills/[a-z0-9-]+", path) or
                    (source["repo"] == "affaan-m/ECC" and path in EXTRAS)):
                raise ValueError(f"Invalid path: {path}")
            name = PurePosixPath(path).name
            if name in names or not re.fullmatch("[0-9a-f]{64}", digest):
                raise ValueError(f"Duplicate skill or invalid digest: {path}")
            names.add(name)
    return sources


def check(sources: list[dict], dest: Path = TARGET) -> dict[str, dict[str, str]]:
    missing: dict[str, dict[str, str]] = {}
    for source in sources:
        pending = {}
        for path, digest in source["paths"].items():
            folder = dest / PurePosixPath(path).name
            if folder.is_symlink() or getattr(folder, "is_junction", lambda: False)():
                raise ValueError(f"Refusing linked destination: {folder}")
            if not folder.exists():
                pending[path] = digest
            elif fingerprint(folder) != digest:
                raise ValueError(f"Files differ from pinned version, preserved: {folder}")
        if pending:
            missing[source["repo"]] = pending
    return missing


def restore(sources: list[dict], missing: dict[str, dict[str, str]],
            installer: Path | None) -> None:
    if not missing:
        return
    if installer is None:
        home = Path(os.getenv("CODEX_HOME") or Path.home() / ".codex")
        installer = home / "skills/.system/skill-installer/scripts/install-skill-from-github.py"
    if not installer.is_file():
        raise ValueError("Pass --installer with the path to Codex's install-skill-from-github.py")
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    if work.resolve() != work:
        raise ValueError("Refusing a linked staging directory")
    with tempfile.TemporaryDirectory(dir=work) as temp:
        stage = Path(temp)
        for source in sources:
            paths = missing.get(source["repo"], {})
            if paths:
                subprocess.run([sys.executable, "-B", str(installer), "--repo", source["repo"],
                                "--ref", source["revision"], "--method", "download",
                                "--dest", str(stage), "--path", *paths], check=True)
        plans = []
        for paths in missing.values():
            for path, digest in paths.items():
                name = PurePosixPath(path).name
                if fingerprint(stage / name) != digest:
                    raise ValueError(f"Downloaded content mismatch: {name}")
                plans.append((stage / name, TARGET / name))
        TARGET.mkdir(parents=True, exist_ok=True)
        for src, dest in plans:
            shutil.copytree(src, dest)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["check", "restore", "list"])
    parser.add_argument("--installer", type=Path)
    args = parser.parse_args()
    sources = read_lock()
    if TARGET.resolve() != TARGET:
        raise ValueError("Refusing a linked skill root")
    if args.command == "list":
        for source in sources:
            for path in source["paths"]:
                print(source["repo"], path)
        return 0
    missing = check(sources)
    if args.command == "restore" and missing:
        restore(sources, missing, args.installer)
        missing = check(sources)
    for source in sources:
        total = len(source["paths"])
        print(source["repo"], f"{total - len(missing.get(source['repo'], {}))}/{total}")
    if missing:
        print("Run python tools/skills.py restore to add missing skills.", file=sys.stderr)
    return int(bool(missing))


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as err:
        raise SystemExit(str(err)) from err
