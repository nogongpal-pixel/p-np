# Terminal states, shared certificates and the order of machines

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · CLOCKS · [Formal machine model](machine-criterion.md) ·
[Source revision](https://github.com/nogongpal-pixel/p-np/tree/53add5d8bdec5057861cdfddcaa87e56da3dc93c/PNP)

## What one finite list of failures means

Let $F$ have Boolean labels at every length, which holds for NP. In the
[collision criterion](../../PNP/PureUniform.lean), the machine and its
polynomial clock may be arbitrary, provided it halts within the clock on
every word. If no positive and negative input, possibly of different
lengths, reach the same final state, a choice of accepting states suffices.
The formal proof handles the finite state list under double negation.
It does not assume a procedure to determine which states are reachable.

Thus $\neg\mathrm{InP}(F)$ is equivalent to requiring for every such machine
and clock that the existence of a colliding pair cannot be refuted.
For $F$ in NP there is an equivalent finite-list version. For every finite
list of trials the existence of one common cutoff, through which each
trial misses a deadline or exhibits a collision, holds under double
negation. The cutoff may depend on the list.

The language must stay fixed here. For any list, take $C$ equal to the
product of the lengths of its state lists. Compare the terminal state tuples
on $0^n$ for $0\le n\le C$. Two lengths $i<j$ give the same tuple. Put the
threshold between them, accepting exactly for $n>i$. Every trial now fails
by $C$, yet the threshold has a fixed polynomial-time machine and each
section has a size-zero circuit. Free constants allow such sections.
[Moving both constants to the front](../../PNP/PureUniformPins.lean) gives
exactly $s+2$ bindings at unchanged size $s$ and unchanged inversion count.

## A certificate common to an entire length

`Shared` asks for one fixed polynomial-time verifier and one polynomial
width. Every accepted witness must be sound. At each length some one
witness must work for every positive input. A P language can use width
zero. A shared verifier implies membership in NP and, by fixing the
successful assignment separately at each length, polynomial-size circuits.
Consequently `PeqNP` is equivalent here to the conjunction of
$\mathrm{NP}\subseteq\mathrm{Shared}$ and $\mathrm{Shared}\subseteq\mathrm{P}$.
This separates two questions without proving either inclusion.

A [linear-time example](../../PNP/PureUniformRare.lean) accepts when the
first bit is one or all bits after it are one. It accepts the empty word.
Use this same predicate on a word followed by a witness. For every $n>0$
and every $m$, exactly one of the $2^m$ witnesses, $1^m$, works for all
positives. Each of the others misses just $01^{n-1}$. A covering list has
to contain a common witness. These are properties of this particular
verifier, and the language belongs to P.

For the usual class ONP, see [Fortnow, Santhanam and Williams, Proposition 5](https://people.csail.mit.edu/rrw/circuit.pdf#page=3).
The nonuniform characterization there concerns inclusion of the whole
class NP. We use no individual-language converse from small circuits to
shared certificates.

## A diagonal with no NP upper bound

[Machine descriptions](../../PNP/PureIndexTable.lean) and
[clock expressions](../../PNP/PureIndexClock.lean) have natural number
codes. The [representation theorems](../../PNP/PureIndex.lean) use
`Good`, which includes validity of the control and actual stopping by the
specified clock at all lengths. Evaluating the programmed output bit at
a finite time always makes sense. Validity has no decidability assertion.

Allow an involution $\pi$ on the indices preserving the clock function
and `Good`. On every word of length $n$ take the complement of the bit
that row $\pi(n)$ gives at time specified by its clock on $0^n$.
This [family](../../PNP/PureDiagonal.lean) is increasing, has size-zero
sections and is outside P, by testing a purported exact row at its own
index in the reordered enumeration. Redundant
[clock expressions](../../PNP/PurePadding.lean) give discrepancies
with each P language at arbitrarily large lengths. Unbounded numerical
clock allowances alone give no lower bound on the actual running times.

The order can also make both the diagonal and its complement miss all NP
rows at arbitrarily large lengths, even at the all-zero inputs. For any
fixed countable Boolean table, reserve arbitrarily late disjoint pairs of
codes of immediately halting constant machines, with equal clocks. For each
row and sign, switch its assigned pairs according to the target bit. The
[zero-clock version](../../PNP/PureZeroOrder.lean) changes only rows with
identically zero time allowance. Apply it to the table of NP output bits.
The rule deciding the swaps depends on the external table. No polynomial
bound on that rule was proved. The example cannot certify an NP upper bound
for the identity order, nor can it disprove one.

As a comparison, the classical relation between tally separation and
single-exponential time separation is discussed by
[Hartmanis, Immerman and Sewelson, pp. 162–164](https://people.cs.umass.edu/~immerman/HIS85.pdf#page=5).
Our length-only language has the same label on **all** words of each length.
A tally language by definition can contain only the designated unary words.
No theorem about E versus NE was used or proved.
