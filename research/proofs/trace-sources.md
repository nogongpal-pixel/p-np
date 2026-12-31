# Which bounds would suffice?

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/9576501a2145039d72211f7e310baf481faf4a87/PNP) · TRACE · [Phase 13](../records/2026-12-31-trace-hardness.md)

This is a comparison with sources consulted on 2026-12-31 UTC.
It is a literature check for a specific implication. There is no claim
of an exhaustive search or of priority. None of the theorems below is
an axiom, an imported proof term or a numerical input to the Lean proofs.

## Exponential time

[Clay's problem page](https://www.claymath.org/millennium/p-vs-np/)
lists the problem as unsolved. In the
[official description, page 9](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf#page=9),
Stephen Cook's Assertion A requires one language in $E$ with exponential
circuit complexity at all sufficiently large lengths. The second part
of Proposition 3 attributes to Kabanets the implication from failure of A
to $P\ne NP$. The constructive project result
[`Assertion`](trace-hardness.md) derives the hard language under equality
and takes the contrapositive. Applying an integer power to the circuit
size expresses a positive rate without real exponentiation.

Two distinctions on the same page matter.

1. Cook describes a weaker sufficient condition for separation. For
   every $E$ language, some length permits a circuit strictly smaller
   than the **maximum of the minima** at that length. Arbitrary slack
   at just one length suffices, provided the statement is universal in
   the language. The recurrence test of this phase requires much more.
   Exact maxima depend on the cost convention, even at short lengths.
2. Cook discusses an oracle relative to which A and equality coexist.
   A relativizing proof of the conditional implication cannot alone
   settle which alternative holds in the unrelativized setting.
   Nothing here establishes a transfer of the project model to oracles.

## Recent superlinear bounds

The following are manuscript claims with different hypotheses. This
review checked their stated parameters and did not audit their proofs.

- [Theorem 2.2, page 7, November 24](https://www.alphaxiv.org/abs/2611.matrix-multiplication-exponent-lower-bound.pdf#page=7)
  concerns a volume lower bound for list distinctness with tensor
  repetitions in a specified range. [Weis, November 25](https://github.com/danielweis/list-distinctness-circuits)
  explains a Boolean circuit consequence of the single-list case.
  The volume statement, its formal counterpart reported there and
  the gate bound are separate items.
- [Williams, Theorem 1, December 13](https://people.csail.mit.edu/rrw/ai-findings/superlinear-circuits-simpler.pdf)
  states a lower bound of order $n(\log n)^{1/88}$ for a family in
  deterministic linear space. This puts the target in exponential
  time. The theorem does not put it in NP or reach Assertion A.
- [Ren, v1, December 27, Theorems 1 and 2](https://arxiv.org/pdf/2612.43459v1)
  invokes the list bound for a lower bound of order $n(\log n)^\sigma$
  with fixed $\sigma>0$ for exact graph three-colorability. Here
  $n=\binom N2$ counts possible edge bits on $N$ vertices. The paper
  also discusses the matrix encoding. The projection and its external
  starting bound have distinct roles.

At any fixed $\sigma$ this growth is smaller than quadratic eventually.
Even if all three arguments are accepted, these rates alone do not
exclude polynomial-size circuits. Nor does a lower bound on **deciding**
a language measure the cost of describing the positive records of
every possible implementation. That extra implication would need a
proof with its own quantifiers and its own resource accounting.
