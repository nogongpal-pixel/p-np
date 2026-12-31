# A fixed NP family without short local rejection proofs

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/9576501a2145039d72211f7e310baf481faf4a87/PNP) · ANTI · [Phase 13](../records/2026-12-31-trace-hardness.md)

## One fixed predicate

On $x$ of length $n$, put $L=2n$. The family
[`Anti.fixed`](../../PNP/PureAntiData.lean) requires a certificate
of length $6(L+1)^5$. Its verifier uses the [unambiguous split](time-diagonal.md)
and a header in $x$. The described machine sees all of $x$.
[AntiCheck](../../PNP/PureAntiCheck.lean) proves NP membership in
the same one-tape model as the other routes.

A row index $v\le L$ can be used at many different times. For each
state $q$ and head position $h\le L$ a row can be active. At an
active site the table gives a set of allowed symbols for each column
$i\le L$. A configuration fits when every tape symbol is allowed
at its column, with positions clipped by $j\mapsto\min(j,L)$.
The number of rows available **per state and clipped position**
is $L+1$. Column conditions within one site are independent.

Row zero must contain the initial facts. For every active site
and every permitted scan, the transition must lead to an active
site with a possibly different row. The written symbol must be
allowed there. Every unmodified column keeps all previously
allowed symbols. At column $L$ a write must also keep the old
possibilities because it represents many physical cells. A head
at $L$ can stay at $L$ even on a left move, in addition to the
ordinary clipped motion.

Forbid an enabled instruction in an accepting state that stays
in place, writes back the same symbol and keeps the state.
This excludes all absorbing accepting halts. It can also exclude
some other configurations.

## What a correct halt implies

[Invariance](../../PNP/PureAntiSound.lean) puts each actual
configuration in some active row, by induction on elapsed time
without a deadline. The finite table therefore rules out an
accepting halt even after more than $L$ steps. [`Brief`](../../PNP/PureAntiDiagonal.lean)
is the existence of such a short table for a genuine machine,
using the specified program, input and horizon.

Let $x$ begin with the machine's own valid header. A correct
halting answer for `fixed` at this single word must be a rejection.
Indeed a positive word supplies a passing table, contradicting
a correct accepting halt. Conversely a `Brief` table could be
encoded, forcing positive membership. Thus correct rejection
also rules out `Brief`. This conclusion holds at **one input**
without assuming correctness elsewhere or any complexity bound.

For a decider of the entire family,
[`one_prefix`](../../PNP/PureAnti.lean) applies simultaneously
on every extension of each legal header. There is no halt in the
first $2n$ steps. At every checkpoint $u\le2n$, if the transition
graph is allowed to choose any scanned symbols, a path of length
at most the state list length reaches a state admitting the
forbidden instruction. The graph can make choices inconsistent
with the real tape.

## Preserving some cells on a path

Let $g$ and $s$ be the lengths of the symbol and state lists.
Choose a list $J$ of columns below $2n$. Start with the real tape
at time $u$. After that point, require actual last-write consistency
only in $J$. Elsewhere the scanned symbol can be selected afresh.
If $u+g^{|J|}\le2n$, [`positive_path`](../../PNP/PureAntiAfter.lean)
gives a path of at most $g^{|J|}s(2n+1)$ transitions to a forbidden
instruction. Its final state, head and scanned symbol differ as
a triple from the actual observation at that time.

The proof uses a [tracker](../../PNP/PureAntiTracker.lean) with
one mode for each choice of the protected symbols.
With no such path, [finite reachability](../../PNP/PureAntiFinite.lean)
closes the tracked region away from the forbidden instructions.
[Attach the first $u$ steps](../../PNP/PureAntiSegment.lean)
and encode the result by [AntiEdition](../../PNP/PureAntiEdition.lean).
The mode budget leaves room to do this, contradicting the absence
of `Brief`. The finite argument actually yields a path, avoiding
any appeal to an infinite selection principle.

Self-review checked the infinite tail at column $L$, the limit per
state and head, the distinction between the actual and alternative
path, and the fact that only protected cells remember their reads.
The [implementation comparison](invariant-implementations.md)
explains why the path lower bound gives no general time separation.
