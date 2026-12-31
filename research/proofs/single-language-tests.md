# Single-language tests and common collisions

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/98e4a3aa11819ba4f34710955abd171dccd0812e/PNP) · SLICE · [Phase 11](../records/2026-12-31-universal-language.md)

The [main target](universal-language.md) $U$ has one fixed,
globally halting verifier. Take its labels $g(n,x)$ by the finite
disjunction over certificates at length $n$. The
[three tests](../../PNP/PureUniversalSlice.lean) below operate
on these labels. Every search in a bit is finite. No polynomial
bound on evaluating the bit is used.

| Test | Meaning of true |
|---|---|
| [`row`](../../PNP/PureUniversalRows.lean) $(j,b)$ | A single coded machine passes through $b$ in its budget. |
| [`miss`](../../PNP/PureSliceBit.lean) $(d,b)$ | No machine of budget $d$ passes through $b$. |
| [`clash`](../../PNP/PureSliceClash.lean) $(d,b)$ | A single pair of oppositely labeled words through $b$ confuses all state observations below. |

Here $j$ codes both a budget and a position in its finite roster.
Out-of-range positions always fail. Passing includes halting on
every word in the window. A clash requires both lengths greater
than $d$ and agreement on bits $0,\ldots,d$. For each $i\le d$
and **every** machine with states and symbols within budget $i$,
the two states observed after the two respective budget clocks
are equal. The inputs may have different lengths. Neither halting
nor equality of the full configurations is required in the clash.
The finite list test is exact by machine relabeling and coverage
of the [roster](../../PNP/PureSliceFrames.lean).

## Logical form

With the verifier and its width fixed, the uniform question is

$$
\begin{aligned}
\mathsf{PeqNP}
 &\ \longleftrightarrow\ \exists j\ \forall b,\ \mathrm{row}(j,b)=1,\\
\neg\mathsf{PeqNP}
 &\ \longleftrightarrow\ \forall j\ \neg\forall b,\ \mathrm{row}(j,b)=1\\
 &\ \longleftrightarrow\ \forall d\ \neg\forall b,\ \mathrm{miss}(d,b)=0\\
 &\ \longleftrightarrow\ \forall d\ \neg\forall b,\ \mathrm{clash}(d,b)=0 .
\end{aligned}
$$

A P machine is covered by a budget and keeps its answers at every
later clock. The finite roster gives one representative valid at
all lengths. The reverse direction reads a globally valid entry
directly. [`arithmetic_rows`](../../PNP/PureUniversalSlice.lean)
also supplies a single natural index of $U$ in the NP listing for
the labels in this formula. These are existence proofs. No concrete
numeral for that index is asserted.

For **positive** failures, each of the following statements is
equivalent to the other two.

$$
\begin{aligned}
&\forall j\ \exists b,\ \mathrm{row}(j,b)=0,\\
&\forall d\ \exists b,\ \mathrm{miss}(d,b)=1,\\
&\forall d\ \exists b,\ \mathrm{clash}(d,b)=1 .
\end{aligned}
$$

Any one would prove separation. The proved converse from separation
has double negation on each existential. For example it gives
$\forall d\ \neg\neg\exists b,\ \mathrm{clash}(d,b)=1$.
See [the finite choice analysis](finite-choice.md).

## Why one pair can handle a whole budget

For individual entries the loss of validity persists. Taking
a common upper bound on finitely many exhibited failure windows yields
a common miss for a budget. The [state readout](../../PNP/PureSliceStates.lean)
marks a state if some positive word in the window reaches it.
Either a negative word reaches a marked state too or this labeling
classifies all words in the window at the sampled clock. Passing
also requires timely halting, ensured for the refinement below.
Different collisions for different
machines would be insufficient for `clash`.

To force one pair, first clock individual state tests so that
the resulting machines halt. A [product](../../PNP/PureSliceProductRun.lean)
retains both final observations. Iteration gives one
[halting refinement](../../PNP/PureSliceRefine.lean) of the
whole list. Include a [prefix reader](../../PNP/PureSliceCommon.lean)
handling short inputs by their labels. In the refinement a
collision of opposite labels gives the desired prefix and all
the state equalities at once.

More precisely, [`Shows.force`](../../PNP/PureSliceForce.lean)
gives, for each budget $d$ and prescribed prefix parameter $k$, a
larger budget $D\ge d$ such that **for every** $b$, a miss at
$(D,b)$ forces the required pair through the same $b$. At $k=d$
this gives `clash` at $(d,b)$. A clash already implies a miss
at $(d,b)$. No claim is made that $D=d$. By monotonicity of
[miss](../../PNP/PureSliceBit.lean) and
[clash](../../PNP/PureSliceClash.lean), a positive hit
survives every larger window and every smaller budget.
These implications alone do not furnish the required positive hits.
