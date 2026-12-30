"""Exact finite checks. No external packages, random choices or input files."""
from collections import Counter
from functools import cache
from itertools import product
import json


def require(condition: bool, label: str) -> None:
    if not condition:
        raise ArithmeticError(label)


def units(mask: int):
    """Iterate the one-bit submasks."""
    while mask:
        yield mask & -mask
        mask &= mask - 1


@cache
def monotones(n: int) -> tuple[int, ...]:
    """Little-endian table: bit x is the output on subset mask x."""
    if n == 0:
        return 0, 1
    smaller = monotones(n - 1)
    return tuple(lo | (hi << (1 << (n - 1))) for lo in smaller
                 for hi in smaller if lo & ~hi == 0)


def bit(f: int, x: int) -> int:
    return f >> x & 1


def from_minterms(n: int, minima: tuple[int, ...]) -> int:
    return sum(1 << x for x in range(1 << n) if any(x & a == a for a in minima))


def essential(n: int, f: int) -> int:
    """Count coordinates with a sensitive edge in either direction."""
    return sum(any(bit(f, x) != bit(f, x ^ (1 << i)) for x in range(1 << n))
               for i in range(n))


@cache
def subset_list(mask: int) -> tuple[int, ...]:
    # Appending a new high bit preserves the increasing Boolean index order.
    values = [0]
    for u in units(mask):
        values += [x | u for x in values]
    return tuple(values)


def restrict(f: int, free: int, ones: int) -> int:
    require(not (free & ones), "bad restriction")
    return sum(bit(f, ones | x) << i for i, x in enumerate(subset_list(free)))


@cache
def split_score(n: int, f: int) -> int:
    """Maximum sum over pivots. A function with no pivotal edge gets zero."""
    m = (1 << n) - 1
    best = 0
    for a in range(m + 1):
        if bit(f, a):
            continue
        for i in units(m ^ a):
            if bit(f, a | i):
                b = m ^ a ^ i
                left = split_score(a.bit_count(), restrict(f, a, i))
                right = split_score(b.bit_count(), restrict(f, b, a))
                best = max(best, 1 + left + right)
    return best


def walk_score(n: int, f: int) -> int:
    """Maximal number of output drops on [0,3]^n, via all unit predecessors."""
    # The two bits of each base-4 digit encode its level. Its low bit is parity.
    # For these finite checks at most 10 drops fit in one byte.
    require(0 <= n <= 10, "walk implementation bound")
    count = 4 ** n
    values = bytearray(count)
    scores = bytearray(count)
    for index in range(count):
        x = sum(((index >> (2 * j)) & 1) << j for j in range(n))
        current = values[index] = bit(f, x)
        best = 0
        for j in range(n):
            if (index >> (2 * j)) & 3:
                prev = index - (1 << (2 * j))
                best = max(best, scores[prev] + (values[prev] > current))
        scores[index] = best
    return scores[-1]


def address(m: int, k: int) -> tuple[int, int]:
    ksets = [x for x in range(1 << m) if x.bit_count() == k]
    n = m + len(ksets)
    table = 0
    for x in range(1 << n):
        u = x & ((1 << m) - 1)
        if u.bit_count() > k or (u.bit_count() == k and bit(x, m + ksets.index(u))):
            table |= 1 << x
    return n, table


def sparse_profiles(n: int, k: int, x: int) -> tuple[bool, bool, int]:
    """Check the lower/upper *extreme* consistent monotone rail extensions.

    Completeness is forced if a branch contains the legal pair (x,~x).
    Soundness is forced if some hash has p subset x and disjoint p,q on
    every enabled branch. No truth tables for general circuits are assumed.
    """
    full = (1 << n) - 1
    complete, sound, inspected = True, False, 0
    for h in product(range(k), repeat=n):
        used = {h[i] for i in range(n) if bit(x, i)}
        ok_true, ok_false = False, True
        for mask in range(1 << k):
            if any(bit(mask, c) and c not in used for c in range(k)):
                continue
            inspected += 1
            p = q = 0
            for i in range(n):
                if bit(mask, h[i]) and bit(x, i):
                    p |= 1 << i
                if not bit(mask, h[i]) or any(
                    i != j and h[i] == h[j] and bit(x, j) for j in range(n)
                ):
                    q |= 1 << i
            ok_true |= (p & x == x and (q | x) == full)
            ok_false &= (p & ~x == 0 and p & q == 0)
        complete &= ok_true
        sound |= ok_false
    return complete, sound, inspected


def run() -> dict:
    data = {}
    for n, expected in enumerate((2, 3, 6, 20, 168, 7581)):
        functions = monotones(n)
        require(len(functions) == len(set(functions)) == expected, f"population {n}")
        hist = Counter()
        for f in functions:
            r = essential(n, f)
            require(split_score(n, f) == r, f"split mismatch {n=} {f=}")
            require(walk_score(n, f) == r, f"walk mismatch {n=} {f=}")
            hist[r] += 1
        data[n] = {"tables": expected, "by_essential_arity": dict(sorted(hist.items()))}
    witness = (14, 22, 25, 26, 28, 38)
    six = from_minterms(6, witness)
    triple = [essential(6, six), split_score(6, six), walk_score(6, six)]
    require(triple == [6, 5, 6], "six-variable witness")
    n, ten = address(4, 2)
    address_pair = [essential(n, ten), walk_score(n, ten)]
    require(address_pair == [10, 9], "address witness")
    tests = checks = 0
    for n in range(1, 5):
        for k in range(1, n + 1):
            for x in range(1 << n):
                a, b, count = sparse_profiles(n, k, x)
                require(a and b == (x.bit_count() <= k), "sparse profile")
                tests += 1
                checks += count
    return {"tables": data, "six_masks": witness, "six_essential_split_walk": triple,
            "address_4_2_essential_walk": address_pair, "sparse_cases": tests,
            "enabled_branches_inspected": checks}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
