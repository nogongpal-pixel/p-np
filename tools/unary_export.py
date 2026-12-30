"""Translate a safe Lean 3.1 JSONL export to constructor-only numerals.

The original is always checked separately. This translation changes only
natural literals and expression indices. It interns expressions after
rewriting because an existing constructor term can coincide with a literal.
Unrecognized record shapes fail rather than passing through unchecked.
"""
from __future__ import annotations

import json
from pathlib import Path

FIELDS = {
    "app": ("fn", "arg"), "lam": ("type", "body"), "forallE": ("type", "body"),
    "proj": ("struct",), "letE": ("type", "value", "body"),
    "const": (), "sort": (), "bvar": (),
}


def encode(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def decode_name(row, names):
    item = row["str"] if "str" in row else row["num"]
    value = str(item["str"] if "str" in item else item["i"])
    parent = names[item["pre"]]
    return parent + "." + value if parent else value


def translate(src: Path, dest: Path) -> dict:
    ids, names, ctors, literals = {}, {0: ""}, {}, {}
    interned = {}

    with src.open("rb") as raw, dest.open("xb") as out:
        def write(row):
            out.write(encode(row).encode("utf-8") + b"\n")

        def intern(term):
            key = encode(term)
            if key not in interned:
                idx = len(interned)
                interned[key] = idx
                write({**term, "ie": idx})
            return interned[key]

        def numeral(n):
            if not (0 <= n <= 100_000):
                raise ValueError(f"Numeral outside the supported range: {n}")
            if not literals:
                literals[0] = intern({"const": {"name": ctors["Nat.zero"], "us": []}})
            if n >= len(literals):
                succ = intern({"const": {"name": ctors["Nat.succ"], "us": []}})
                for k in range(len(literals), n + 1):
                    literals[k] = intern({"app": {"fn": succ, "arg": literals[k - 1]}})
            return literals[n]

        for line in raw:
            row = json.loads(line)
            if "ie" in row:
                old = row.pop("ie")
                if old != len(ids) or len(row) != 1:
                    raise ValueError(f"Unexpected expression index or record: {old}")
                kind, node = next(iter(row.items()))
                if kind == "natVal":
                    ids[old] = numeral(int(node))
                else:
                    for field in FIELDS[kind]:
                        node[field] = ids[node[field]]
                    ids[old] = intern(row)
                continue
            if "in" in row:
                idx = row["in"]
                name = names[idx] = decode_name(row, names)
                if name in ("Nat.zero", "Nat.succ"):
                    ctors[name] = idx
            elif "il" in row or "meta" in row:
                pass
            elif "inductive" in row:
                obj = row["inductive"]
                for key in ("types", "ctors", "recs"):
                    for entry in obj[key]:
                        entry["type"] = ids[entry["type"]]
                        for rule in entry.get("rules", []):
                            rule["rhs"] = ids[rule["rhs"]]
            elif "def" in row or "thm" in row:
                obj = row.get("def") or row["thm"]
                for field in ("type", "value"):
                    obj[field] = ids[obj[field]]
            else:
                raise ValueError(f"Unsupported record: {list(row)}")
            write(row)
    return {"expressions_before": len(ids), "expressions_after": len(interned),
            "largest_constructor_numeral": max(literals, default=None)}
