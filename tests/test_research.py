"""Independent regression checks on the small examples, not proof certificates."""
from functools import cache
from itertools import product
from math import comb
from unittest import TestCase

from research.experiments import finite as f


def score(groups, capacity, label):
    """Forward recursion on coordinate orbits, with direct Boolean evaluation.

    Permutations within each group preserve the label. Sort each group's
    digits to retain multiplicity, allowing just one move per distinct digit.
    """
    stop = 2 * capacity + 1

    @cache
    def best(state):
        now = label(*(sum(d % 2 for d in group) for group in state))
        answer = 0
        for i, group in enumerate(state):
            for j, digit in enumerate(group):
                if digit == stop or (j + 1 < len(group) and group[j + 1] == digit):
                    continue
                advanced = (*group[:j], digit + 1, *group[j + 1:])
                nxt = (*state[:i], advanced, *state[i + 1:])
                after = label(*(sum(d % 2 for d in g) for g in nxt))
                answer = max(answer, int(now > after) + best(nxt))
        return answer

    try:
        return best(tuple((0,) * n for n in groups))
    finally:
        best.cache_clear()


def invert_ordered(bits):
    """Boolean model of the recursive threshold inverter, including NOT cost."""
    if not bits:
        return (), 0
    h = len(bits) // 2
    mid = not bits[h]
    folded = tuple(b or (a and mid) for a, b in zip(bits[:h], bits[h+1:]))
    inv, q = invert_ordered(folded)
    return (*(x and mid for x in inv), mid, *(x or mid for x in inv)), q + 1


class SmallExamples(TestCase):
    def test_three_variable_population_by_filtering(self):
        brute = {g for g in range(256)
                 if all(f.bit(g, x) <= f.bit(g, y)
                        for x, y in product(range(8), repeat=2) if x & ~y == 0)}
        self.assertSetEqual(brute, set(f.monotones(3)))
        for g in brute:
            def label(a, b, c):
                return f.bit(g, a + 2 * b + 4 * c)
            self.assertEqual(f.walk_score(3, g), score([1] * 3, 1, label))
            self.assertEqual(f.split_score(3, g), f.essential(3, g))

    def test_six_witness_in_pair_coordinates(self):
        def label(p, r, a, z):
            return (p == 2 and r + z > 0) or (r == 2 and a + p > 0)
        g = f.from_minterms(6, (14, 22, 25, 26, 28, 38))
        for x in range(64):
            a, b, c, d, e, z = (x >> i & 1 for i in range(6))
            self.assertEqual(f.bit(g, x), label(b+c, d+e, a, z))
        self.assertEqual((f.essential(6, g), f.split_score(6, g),
                          score([2, 2, 1, 1], 1, label)), (6, 5, 6))

    def test_two_group_capacity_bound(self):
        for a, b, t in ((2, 3, 1), (3, 3, 1), (3, 4, 1), (4, 4, 1), (3, 3, 2)):
            with self.subTest(a=a, b=b, t=t):
                def label(i, j, u, v):
                    return (i*j > 0) or (i == a and u == 1) or (j == b and v == 1)
                actual = score([a, b, 1, 1], t, label)
                self.assertEqual(actual, (a + b + 2) * t - min(t, a - 2, b - 2))

    def test_address_window_walk(self):
        for m in range(4, 20):
            for k in range(2, m - 1):
                addresses = [{(i + j) % m for j in range(k)} for i in range(m)]
                addresses.append(set(range(k-1)) | {k})
                self.assertEqual(len(set(map(frozenset, addresses))), m+1)
                self.assertLessEqual(m+1, comb(m, k))
                for i, (old, new) in enumerate(zip(addresses, addresses[1:])):
                    self.assertEqual(old - new, {i})
                    self.assertEqual(len(new - old), 1)
        n, g = f.address(4, 2)
        self.assertEqual(f.essential(n, g), 10)

    def test_sparse_collision_boundary(self):
        for n in range(1, 4):
            for k in range(1, n + 1):
                for x in range(1 << n):
                    covered, sound, _ = f.sparse_profiles(n, k, x)
                    self.assertTrue(covered)
                    self.assertEqual(sound, x.bit_count() <= k)

    def test_threshold_inversion(self):
        for p in range(8):
            for weight in range(2 ** p):
                bits = tuple(i < weight for i in range(2 ** p - 1))
                outputs, cost = invert_ordered(bits)
                self.assertEqual(outputs, tuple(not x for x in bits))
                self.assertEqual(cost, p)

    def test_pair_extension_and_clamping(self):
        n = 4
        words = range(1 << n)
        for g in f.monotones(n):
            for a in range(n + 1):
                # Start with no more than the declared layer guarantee.
                pairs = {}
                for i in range(a, n + 1):
                    old = [f.bit(g, x) if x.bit_count() == i else x.bit_count() > i
                           for x in words]
                    pairs[i, i] = old
                    for j in range(i + 1, n + 1):
                        old = [sum(old[x & ~(1 << h)] for h in range(n)) >= n-i
                               for x in words]
                        pairs[i, j] = old
                for b in range(a, n + 1):
                    for x in words:
                        w = x.bit_count()
                        got = w > b or any(
                            w >= i and all(pairs[i, j][x] for j in range(i, b + 1))
                            for i in range(a, b + 1))
                        self.assertEqual(got, w > b or (w >= a and bool(f.bit(g, x))))

    def test_anchor_switch_on_positive_and_negative_supports(self):
        n = 3
        words = range(1 << n)
        for g in f.monotones(n):
            for a, d in product(words, range(n + 1)):
                witnesses = [u for u in words if a & ~u == 0 and f.bit(g, u)
                             and (u ^ a).bit_count() <= d]
                for x in words:
                    cert = any(u & ~x == 0 for u in witnesses)
                    height = x.bit_count()
                    if a & ~x == 0:
                        height = max(height, a.bit_count() + d + 1)
                    if f.bit(g, x):
                        self.assertTrue(height <= x.bit_count() or cert)
                    else:
                        self.assertFalse(cert)
