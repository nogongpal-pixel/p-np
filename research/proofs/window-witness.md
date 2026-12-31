# Extracting one language from a finite-window obstruction

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/e2a38dae8193331e0ceb3953684da3e8911b7376/PNP) · TRANSFER · [Phase 9 definitions](finite-windows.md)

## The exact logical result

`Witness` means that one NP language is outside P in the project's
[uniform model](machine-criterion.md). Put $q(n)=n$ and write
$B(e,d,b)$ for `failsAt (budget e) q (budget d) b`. This is a Boolean
test over explicit finite descriptions and input words. The new
[equivalence](../../PNP/PureGapWitness.lean) is

$$
\mathsf{Witness}\quad\longleftrightarrow\quad
\exists e\ \neg\exists d\ \forall b\ B(e,d,b)=0.
$$

The same right side with an arbitrary fixed polynomial certificate
length, encoded by a natural number, is `Obstruction`. We obtain
`Witness ↔ Obstruction` without an outer double negation. The same
equivalence holds with `NoDomination`, `FiniteGap`, `BitGap` and
`Persistent`, preserving any double negations **inside** those definitions.
In particular the positive arithmetic condition
$\exists e,k\ \forall d\ \exists b,\ \mathrm{trial}(e,k,d,b)=1$
suffices to exhibit one NP language outside P. No implication back to
these positive hits is required.

None of these results gives a value of $e$ with the displayed property.
`PeqNP` implies $\forall e,k\ \exists d\ \forall b,\ \mathrm{trial}(e,k,d,b)=0$.
We do not reverse that last implication by constructive logic alone.

## How one language suffices

1. **Pay for the simulation.** A [polynomial-length suffix](../../PNP/PurePadPullback.lean)
   of any fixed tape symbol can be produced by one fixed machine.
   Use a finite coefficient list, successive multiplications by the
   input length and additions of constants. Preserve the input and
   return to cell zero. This pulls any polynomial-time decision from
   the prepared configuration back to the ordinary input.
2. **Normalize certificate lengths.** One [simulation](../../PNP/PureTriples.lean)
   packs triples of virtual cells into one physical cell, with
   initially encoded input bits and a suffix for unfilled slots.
   Thus for $p$ polynomial, a decider on `Lift.encode x (p n)`
   yields a decider on $x$. Apply this [three times](../../PNP/PurePadClosure.lean)
   to the increasing NP family constructed from any $G$ in NP.
   The first encoding uses the width of $G$'s verifier, the next
   two use the current length. A target $F$ results with verification
   width $n$, both [comparison matrices](crossing-matrices.md), and
   implications $F\in P\Rightarrow G\in P$ and
   $\mathsf{Small}(F)\Rightarrow\mathsf{Small}(G)$.
3. **Make all rows total.** A [clock compiler](../../PNP/PureClocked.lean)
   observes any machine's accept bit after $m=p(n)$ steps. Each
   token is consumed exactly once. The simulated head after $i$
   steps is at most $i$, while token $i$ lies at $n+i$.
   With tokens already present the time allowance is
   $(2(n+m)+3)(m+1)$. Step 1 also pays for their preparation.
   No stopping guarantee on the simulated machine is used.
   Thus for every roster entry the predicate `shownBy` has a
   polynomial-time verifier when its width polynomial is fixed.
4. **Combine the rows.** Two verifiers of width $n$ can be
   [joined](../../PNP/PureBranch.lean). The first input bit selects
   a branch and one trailing witness bit is discarded. A decider
   for the joined language yields deciders for both by prepending
   the selector. This handles the empty original input as well.
   Iterate the construction together with step 2. For a fixed
   verifier frame and width there is a [single NP language](../../PNP/PureClockClosure.lean)
   whose membership in P would give **one** deterministic frame
   handling every `shownBy` row at every window. Add caps and clocks
   when combining two such bounds. Absorbing halts preserve answers.
5. **Read off the obstruction.** Any locally legal verifier has a
   representative entry with identical labels on its window.
   A frame deciding every row therefore dominates the entire local
   test. If no frame dominates, the single language constructed in
   step 4 is outside P. No selection of an individually hard roster
   member occurs. Another application of step 2 gives a hard
   increasing language with exactly input-length certificates.

For the converse, normalize a separating language by step 2. One budget
$e$ covers its verifier at every length. Any single $d$ passing all
windows would make `DFit (budget d) b F` true for every $b$. This
contradicts the [fixed-language criterion](../../PNP/PureWindowFixed.lean)
for exclusion from P. This direction needs no positive selection of
a globally correct machine from machines on finite windows.
