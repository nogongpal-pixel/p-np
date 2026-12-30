# Hard intervals

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · attempt · LOWER_01 / BANDS_01 · goal P_NE_NP · E000025, E000036–E000038

Started at E000004 and git `197db7f5f3ee8ee0886b78ff69107b3c86eb72d6`.
Evidence snapshot [be0d28a](https://github.com/nogongpal-pixel/p-np/tree/be0d28a0bf3633c89bda1d2a37d3050d2e1d6c48).
The [audit](../reviews/2026-12-30-first-circuit-audit.md) is self-review.
Full ledger check at E000056 listed no integrity or freshness issues.

**Target.** Find whether a narrow weight interval supplies an easier
route to an unrestricted NP circuit lower bound. Work in the binary
circuit model on the Boolean cube, with length-dependent choices.
The [fixed-width source](../sources.md) gives a polynomial for each
constant width. It leaves the width dependence and converse open for
the proposed path test.

**Test and stop.** Distinguish a sparse initial segment from a band of
the same width near the middle. Test a one-layer separator, then an
adjacent negative layer. Stop at an explicit general size transfer or
an obstruction. A fixed NP language meeting a superpolynomial lower
bound would be required for the main goal.

**Outcome.** [Sparse simulation](../proofs/sparse.md) handles initial or
terminal logarithmic segments. [Theorem I and Lemma L](../proofs/intervals.md)
show that a linear number of marked transitions with total loss below
one already forces hardness on a short band and then on a single
weight layer. Conversely a hard layer can supply two alternating
laws via the [weight argument](../proofs/vote.md). This is an equivalence
at the P/poly threshold. The [constructive interval proof](../../PNP/PureBands.lean)
verifies the extraction in the list model. Checked with `lake build`,
`python -B tools/verify.py` and the first kernel target list.

**Disposition.** Inconclusive on producing the required hard language.
Keep the route open. Next verify the sufficient direction from a
general shared circuit through exact layer comparison, counting gates
in Lean. The open mathematical test is whether a dense band of growing
span has a better size transfer. It would change what path length is
sufficient, not give the needed path automatically.
