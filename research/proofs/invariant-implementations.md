# Implementation dependence of short rejection proofs

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/9576501a2145039d72211f7e310baf481faf4a87/PNP) · ANTI · [Phase 13](../records/2026-12-31-trace-hardness.md)

## The quantifier on implementations

For one machine select one legal header bound $R$. If the machine
rejects every word starting with its header at $R$, require at least
one such word $x$ with a [short table](local-invariants.md).
[`Coverable`](../../PNP/PureAntiCover.lean) requires this implication
for some $R$. For `HasCover F` some implementing machine must have
that property and decide $F$ under some time bound. The latter
bound need not be polynomial.

[`Local`](../../PNP/PureAntiShield.lean) asks for a protected
checkpoint on one of those words in the same situation. With $g$
symbols, $u$ steps and a list $J$ below $2n$ satisfying
$u+g^{|J|}\le2n$, protection means absence of an alternative path
to the forbidden instruction when only $J$ has to remember writes.
This condition suffices for `Coverable`. Existence of a table
on a legal header is decidable via its equivalence to membership
of the fixed NP language, so a double negation at this step causes
no logical loss.

[`restricted_cover`](../../PNP/PureAntiCover.lean) says
$F=\texttt{Anti.fixed}$ belongs to NP and lacks `HasCover`.
Every decider rejects every word starting with its own legal
header and lacks a table at each one. Consequently either of
the two assertions below would imply separation.

- Every P language has a `Local` implementation.
- Every P language has a `Coverable` implementation.

Both assertions are open here. Specializing the second one to $F$
merely gives an equivalent form of $F\notin\mathrm P$.

## A counterexample to requiring every implementation

[Probe](../../PNP/PureAntiProbe.lean) decides the empty language
in at most $3+n(6n+10)$ steps by [AntiClock](../../PNP/PureAntiClock.lean).
During the run it uses equal-colored marks at positions $i,i+1$
for $1\le i\le n-2$ and cycles through three colors. At corresponding
checkpoints the state and head are the same, with the head at zero.

A common row for two different pairs of position and color would
also cover a configuration obtained by replacing just the second
mark in one snapshot by the symbol at the same position in the other
snapshot. [AntiSeparation](../../PNP/PureAntiSeparation.lean)
shows that the mixed configuration would force acceptance. By
[the packing argument](../../PNP/PureAntiPacking.lean) those
$3(n-2)$ snapshots of **a single input** need distinct rows.
For $n\ge8$ they exceed $2n+1$. No short table exists at legal
$R\le2n$.

[Wrap](../../PNP/PureAntiWrap.lean) can perform this check ahead
of an arbitrary P decider while retaining the input in a separate
component of each symbol. [`counterexample`](../../PNP/PureAntiBarrier.lean)
therefore gives at least one polynomial implementation of every
P language that lacks short tables at all these lengths and caps.
That does not rule out a different implementation satisfying the
existential condition.

## Identical runs and distinct properties

[`Probe.one_bit`](../../PNP/PureAntiTwin.lean) changes only the
acceptance bit of the unreachable pass state. On every common input
and at every time, configurations, result bits, halt bits and observed
flags coincide. The modified machine satisfies `Local`. On each
long enough common word under a legal cap the modified machine has
a short table while the original lacks one. Their descriptions have
different header bits, so comparing two runs on the same word must
be distinguished from supplying each one's own description.

A second change [introduces a fresh symbol](../../PNP/PureAntiMask.lean)
that can never occur in a real computation. The sole new accepting
state can be reached only by reading that symbol. One mode can
exclude it in every column, while the [alternative paths](../../PNP/PureAntiMaskPath.lean)
still prevent a protected checkpoint for the modified probe.
[`strict_implementation`](../../PNP/PureAntiStrict.lean) proves
`Coverable` together with failure of `Local` for that implementation.

Self-review checked which inputs and headers are held fixed, the
cost of the marker rounds, the strict row count at $n=8$ and the
distinction between changing a decider and changing a language.
The counterexamples leave the existential principles unresolved.
