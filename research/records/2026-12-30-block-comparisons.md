# Block comparisons

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · attempt · LOWER_01 / PIVOT_01 · goal P_NE_NP · E000027–E000035, E000040

Started at E000004 and git `197db7f5f3ee8ee0886b78ff69107b3c86eb72d6`.
Evidence snapshot [be0d28a](https://github.com/nogongpal-pixel/p-np/tree/be0d28a0bf3633c89bda1d2a37d3050d2e1d6c48).
The [audit](../reviews/2026-12-30-first-circuit-audit.md) is self-review.
Full ledger check at E000056 listed no integrity or freshness issues.

**Target.** Accumulate lower bounds across disjoint nonconstant monotone
blocks with a general monotone outer function. Count all binary AND/OR
and unary NOT gates, allowing sharing. The preceding OR and majority
arguments in the [sources](../sources.md) did not justify counting
every essential variable for this method.

**Test and stop.** Require an unconditional budget implication with
an explicit score, or a witness against the proposed rule. Compare
majority and OR first, exhaust small arities through five and stop the
enumeration after checking separately specified larger examples.
Both three-bit examples score three. The first test of equal pivotal
and walk scores that failed in this search was [the arity-six table](../proofs/witnesses.md).
The selector family then showed why walk scores can miss most variables.
The two witnesses also have direct proofs.

**Outcome.** Succeeded on the structural question. The [pivotal and walk
comparisons](../proofs/block-walks.md) have different assumptions.
[Voting](../proofs/vote.md) gives an explicit polynomial overhead for
identical blocks. [Iteration](../proofs/iteration.md) and the
[rate example](../proofs/address-rate.md) quantify a gap that can occur
even in P. The rate claim uses only the indicated external lower bound.
The [finite run](../runs/finite-02/manifest.json) does not certify the
asymptotics. Checked with `python -B tools/verify.py --full` and the
[constructive theorem list](../../verification/phase1.json).

**Disposition.** Close this form of the composition question as succeeded.
There is no unrestricted NP lower bound. Disjoint hard blocks still
consume input length. The next test belongs to PACK and BANDS, where no
product-law decomposition is assumed.
