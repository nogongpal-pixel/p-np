# Shared coordinates

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · attempt · LOWER_01 / PACK_01 · goal P_NE_NP · E000026 and E000039

Started at E000004 and git `197db7f5f3ee8ee0886b78ff69107b3c86eb72d6`.
Evidence snapshot [be0d28a](https://github.com/nogongpal-pixel/p-np/tree/be0d28a0bf3633c89bda1d2a37d3050d2e1d6c48).
The [audit](../reviews/2026-12-30-first-circuit-audit.md) is self-review.
Full ledger check at E000056 listed no integrity or freshness issues.

**Target.** Avoid the length cost of disjoint blocks by sharing positions
between steps. Test arbitrary growing component anchors and arbitrary
laws concentrated near a polynomial number of anchors. Keep the
test size and the target predicate separate.

**Test and stop.** Either amortize the same positions across linearly
many hard steps against all polynomial test sizes, or prove a charging
inequality for the stated packing model. Start with equal-rank
neighbors. Check both directions of local anchors, then allow different
anchors on each segment and no inter-step independence. The stopping
condition was an inequality surviving that last relaxation.

**Outcome.** [The component argument](../proofs/sparse-fibers.md)
requires nearly as many ranks as coordinates at logarithmic radius.
[The concentration bound](../proofs/concentration.md) charges expected
weight increase even with overlap. It rules out one fixed polynomial
bound on support size across all budgets for linear-length paths of
loss below one. It uses true-to-false steps and a monotone target.
Checked the small-input change of tests with `python -B tools/verify.py`.
The bound is analytic, independent of that regression test.

**Disposition.** The concentrated construction failed by a proved
obstruction. Continue only with an explicit diffuse model or a new
restriction on the laws. The [interval equivalence](../proofs/intervals.md)
shows why existence for arbitrary monotone NP predicates would face
the full P/poly problem. A short description of a high-support
distribution alone does not meet the counting hypothesis. A useful
next test is whether concentration around a succinctly represented
family still allows a small monotone certificate test.
