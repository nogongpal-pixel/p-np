# One language and one verifier at many widths

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/888cb099f40be307833f8e9d33646212c75611c4/PNP) · WIDTH · [Phase 12](../records/2026-12-31-certificate-width.md)

## Exact extension condition

Write $W_n(F)$ for a polynomial-time verifier with one witness
bit per input bit. A word is accepted at a specified width when
some suffix of that length makes the verifier accept the entire
concatenation. No input delimiter is supplied. Set

$$
P_k(F)\quad\equiv\quad
\forall x,\ F(x)\longleftrightarrow
              \exists z\in\{0,1\}^k,\ F(xz).
$$

A [pruned language](../../PNP/PurePruneSplit.lean) satisfies
$P_k$ for every $k$. Every prefix of a positive word is
positive, and each positive word has a positive extension
at every longer length.

[`all_lengths_iff`](../../PNP/PurePruneCore.lean) shows that one
polynomial-time verifier works at **every** width $m\ge n$
for the same $F$ exactly when $W_n(F)$ and pruning both hold.
Here are the two directions.

- With the common verifier, split a witness of length $n+2k$
  into $k$ bits appended to the input and $n+k$ bits for the
  new word. Its total length is $2(n+k)$. This gives $P_k$.
- With a verifier for $W_n(F)$, reverse that argument for
  $m=n+2k$. On an odd total length, discard the last bit first.
  [The parity dispatch](../../PNP/PurePruneParity.lean) and
  the machine with its last bit discarded are both polynomial.
  The original verifier and the common verifier can differ.

The condition $P_1$ already gives all the needed extensions
under $W_n(F)$ by iteration. The equivalence concerns
finite extensions. It makes no selection of an infinite path.

## Two widths

For fixed $d$, ask only for one verifier at $n$ and $n+d$.
The [classification](../../PNP/PurePrunePair.lean) is

| Shift | Necessary and sufficient conditions |
|---|---|
| $d=2k$ | $W_n(F)$ and $P_k(F)$ |
| $d=2k+1$ | $W_n(F)$ |

In the even case the same split proves both implications.
In the odd case a parity test separates the two uses of
the verifier. It can discard exactly $d$ bits on odd lengths.
The [unique shift](../../PNP/PurePrune.lean) sufficient for
the all-length property for every $F$ is $d=2$. For an odd
shift take the language containing only the empty word.
For $d=2k$ with $k\ne1$ use the [language of lengths
$k j$](../../PNP/PurePrunePeriod.lean). This includes the
$k=0$ case. It has $P_k$ while length zero is accepted and
length one is rejected. All counterexamples belong to P.

## A fixed complete example

The [width construction](width-threshold.md) uses
$s(L)=3(L+C(L)+1)$ and positions beginning at zero. Define a
[guard](../../PNP/PureTreeData.lean) by requiring the first
gap at $3L+2$ and a one at the last padding flag
$3(L+C(L))+2=s(L)-1$. A word missing a guard satisfies
the new verifier vacuously. When there is a guard the
verifier requires the earlier virtual-word check. All read
positions of the guard lie below $s(L)$. Thus a guard
[already in the input](../../PNP/PureTreeGate.lean)
persists under extensions. It also holds on encoded data.

Let $F$ be the projection at width $n$. For an input with
no guard an [all-zero certificate](../../PNP/PureTreePrefix.lean)
of any length suffices. With a guard already present,
$s(L)\le n$. Every length $q(n)$ with
$s(L)+C(L)\le n+q(n)$ leaves room for all the positions
that can affect the answer. Take the needed prefix of a
previous witness and zero-fill if necessary.
[`Tree.agree`](../../PNP/PureTreeWidths.lean) therefore applies
whenever $n\le3q(n)+2$, since $3C(L)\le s(L)$.
The unrestricted union over all certificate lengths also gives $F$.

[`Tree.complete`](../../PNP/PureTree.lean) proves NP membership
using width $n$ and retains the time and circuit implications from
the embedding. The other width functions do not have a computability
hypothesis. [`Width.simultaneous_tests`](../../PNP/PureWidthTree.lean)
fixes one actual machine and frame for all these widths.
For every budget and every window the bits `miss` and `clash`
are identical to those at width $n$. These are the
[single-language tests](single-language-tests.md). This is
an identity of truth values across the widths, with no upper
bound on the time to compute the tests.
