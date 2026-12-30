"""Build a separate source view using only the constructive development and Init."""
from pathlib import Path
import re

SPARSE = Path("PNP/Sparse.lean")
TRANSCRIPT = Path("PNP/Transcript.lean")


def part(text, start, end):
    """Fail if either expected boundary moves or becomes ambiguous."""
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError(f"Missing or ambiguous boundary: {start} or {end}")
    i, j = text.index(start), text.index(end)
    if j <= i:
        raise ValueError("Unordered Lean source boundaries")
    return text[i:j].rstrip() + "\n\n"


def reduced(src, text):
    if src == SPARSE:
        return ("import Init\n\n" +
                part(text, "namespace PNP.Sparse\n", "theorem complete ") +
                part(text, "theorem monotone ", "/-- For the sparse application") +
                "end PNP.Sparse\n")
    if src == TRANSCRIPT:
        return ("import Init\n\nnamespace PNP\n\n" +
                part(text, "inductive Bin\n", "def Bin.eval ") +
                part(text, "inductive Program ", "variable {W : Type}\n\n/-- Existence") +
                "namespace Program\n\n" +
                part(text, "def size ", "def eval ") +
                "end Program\nend PNP\n")
    if src == Path("PNP.lean"):
        return "".join(line + "\n" for line in text.splitlines()
                       if line.startswith("import PNP.Pure"))
    raise ValueError(f"Unexpected reduced module {src}")


def isolate(order, folder):
    """Leave every Pure module byte-for-byte intact, with no prior compiled files."""
    folder.mkdir()
    selected = []
    for mod, src in order:
        if mod.startswith("PNP.Pure"):
            content = src.read_bytes()
        elif src in {SPARSE, TRANSCRIPT, Path("PNP.lean")}:
            content = reduced(src, src.read_text(encoding="utf-8")).encode("utf-8")
        elif mod in {"PNP.Path", "PNP.Bands"}:
            continue
        else:
            raise ValueError(f"Unclassified module {mod}")
        imports = re.findall(rb"^import ([^\r\n]+)", content, re.M)
        if not imports or any(x != b"Init" and not x.startswith(b"PNP.") for x in imports):
            raise ValueError(f"Unexpected import in {src}")
        target = folder / src
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(content)
        selected.append((mod, src))
    return selected


def compare_binders(first, second):
    """Check 3.1 graphs have identical records up to hygienic binder spelling.

    Expression variables use de Bruijn indices. Require exact indices and exact
    content of every expression, declaration, universe and rule. Only numeral
    components of internal binder *names* may change, never global references.
    """
    import json
    from itertools import zip_longest

    changed, hygiene, protected = set(), set(), set()
    renumbered = references = 0

    def declaration(obj):
        protected.add(obj["name"])
        for key in ("levelParams", "all", "ctors"):
            protected.update(obj.get(key, []))
        for rule in obj.get("rules", []):
            protected.add(rule["ctor"])
        if "induct" in obj:
            protected.add(obj["induct"])

    with first.open("rb") as left, second.open("rb") as right:
        for i, (a, b) in enumerate(zip_longest(left, right), 1):
            if a is None or b is None:
                raise ValueError(f"Export lengths differ at line {i}")
            row = json.loads(a)
            if a != b:
                other = json.loads(b)
                if ("num" not in row or "num" not in other or
                        row["num"]["pre"] not in hygiene or
                        type(row["num"]["i"]) is not int or type(other["num"]["i"]) is not int or
                        {**row, "num": {**row["num"], "i": other["num"]["i"]}} != other):
                    raise ValueError(f"Non-binder export mismatch at line {i}")
                changed.add(row["in"])
                renumbered += 1
            if "in" in row:
                node = row.get("str") or row["num"]
                if node["pre"] in changed:
                    changed.add(row["in"])
                if node["pre"] in hygiene or node.get("str") == "_hygCtx":
                    hygiene.add(row["in"])
            elif "il" in row:
                if "param" in row:
                    protected.add(row["param"])
            elif "ie" in row:
                if "proj" in row:
                    protected.add(row["proj"]["typeName"])
                if "const" in row:
                    protected.add(row["const"]["name"])
                for binder in ("lam", "forallE", "letE"):
                    if binder in row and row[binder]["name"] in changed:
                        references += 1
            elif "def" in row or "thm" in row:
                declaration(row.get("def") or row["thm"])
            elif "inductive" in row:
                for category in ("types", "ctors", "recs"):
                    for decl in row["inductive"][category]:
                        declaration(decl)
            elif "meta" not in row:
                raise ValueError(f"Unknown export record at line {i}")
    if changed.intersection(protected):
        raise ValueError("A changed binder name is also used as a global or universe name")
    return {"hygiene_counters": renumbered, "renamed_binders": references}
