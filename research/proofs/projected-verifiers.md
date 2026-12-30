# How much can certificates explain on one Hamming layer?

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · CERTIFY · [Definitions and pair construction](layer-discrepancy.md) ·
[Lean sources at audit](https://github.com/nogongpal-pixel/p-np/tree/f54bbf05d7c0be3575e3215cb2e71f4cab7610b8/PNP)

## Setup and conclusions

Write $h=\lfloor n/4\rfloor$, $K=2^h$ and $p=2K$. Use the first largest Hamming
layer of size $H$. In the [original construction](../../PNP/PureBalanceFamily.lean)
the budget $s$ is the largest feasible integer at most $2^n$. Put
$b(n,s)=n+2+(2(n+2)+2)s+1$ and $M=p^2(2b(n,s)+1)$. Feasibility requires $2M\le H$.
There are $M$ marked positives $A$, $M$ marked negatives $B$ and $R=H-2M$
remaining points. The hit counts of each affordable test differ by less than $M/p$.
The estimates below that use all $H$ points also use the strict bound $pR<M$
under the room hypothesis in the Lean statements. These hypotheses hold
eventually. The target on the whole cube is increasing.

All circuits have free constants and inputs, shared wires and unit costs for AND, OR and NOT.
A projection on $m$ certificate bits gives label $1$ if some assignment of those bits
makes the circuit output $1$. In the table, circuit size is bounded by a fixed
polynomial $P(n+m)$, $j$ is any natural number with $n\le 2^j$, and the constant
$e$ and the lower threshold on $n$ can depend on the polynomials. Accuracy $C/H$
uses the uniform distribution on this layer only.

| Premise on the original target | Necessary width for every sufficiently large $n$ |
|---|---|
| Exact projection on the cube | $3h<m+je$ |
| Accuracy at least $1/2+1/(2U(n))$, at most one accepting certificate per point of $B$ | $3h<m+je$ |
| Complemented prediction meets that threshold, at most one accepting certificate per point of $A$ | $3h<m+je$ |
| Absolute bias at least $1/(2K)$, unrestricted overlap, labels required only on the layer | $2h<m+je$ |

Here $U$ is any fixed polynomial positive at the lengths considered. The middle
rows use projection labels on the whole cube. In particular they do not permit
substituting $K$ for the polynomial. Even the first row permits $m=n$. This
does not disqualify the original target from NP.

## A block pays for all its witnesses together

Let $v$ bound the circuit size at a single length. Write
$L(n,t)=2t+n\cdot\mathrm{cutCost}(n)$ for the cost of implementing an ordinary
circuit at this weight by a monotone test. Set
$D=\mathrm{need}(n,L(n,v+1),1)$, where
$\mathrm{need}(n,s,k)=2(2k)^2(2b(n,s)+1)(n+1)$.
A block of up to $w$ witnesses gives a deterministic disjunction of size at most
$w(v+1)$. The [budget calculation](../../PNP/PureBalanceSharp.lean)
makes that test affordable for $w>0$ and $wD\le K^2$.
For a sound verifier this disjunction never hits $B$, hence hits strictly
fewer than $M/p$ points in $A$.

A shared list of $t$ witnesses covering $A$ must therefore satisfy
$K^3<tD$ assuming $2D\le K$. Otherwise choose $w>0$ with $t\le pw\le t+p$.
Then $pwD\le K^3+pD\le pK^2$, so $p$ blocks could cover $A$,
but their combined hit count is strictly below $M$. Compare
[the first grouping argument](../../PNP/PureBalanceBlocks.lean), giving
$t>2K^2 S(n)$ eventually for every polynomial $S$ when the verification
circuit is small and the width polynomial.

Take the list of all $2^m$ witnesses for an exact verifier. If $m>n$ the desired
width estimate already holds. If $m\le n$ take $v=P(2n)$, which makes $D$
polynomially bounded by $n^e$ eventually. Now $K^3<2^mD\le 2^{m+je}$.
[The width and circuit may both vary after $n$](../../PNP/PureBalanceArbitrary.lean).

## When can one sum hit differences?

For a positive bias, $A$-hits need only be subadditive. To subtract $B$-hits
after summing over disjoint blocks it suffices that a point of $B$ has at most
one accepting certificate up to pointwise bit equality. Then those hit counts
add exactly. The roles reverse for negative bias.
[Joining the blocks](../../PNP/PureBalanceOverlap.lean) and
[accounting for the remainder](../../PNP/PureBalanceTrade.lean) gives, for
$d>0$ and $(2^m+d)D\le dK^2$, the inequality $pC<(K+d)H$
for the relevant direction. Here each block width is rounded up so that its
product with $d$ lies between $2^m$ and $2^m+d$.

For $u=U(n)>0$ choose $d$ with $K\le 2ud\le K+2u$. Once $2u\le K$ we have
$ud\le K$. If $4uD\le K$ and $2^m4uD\le K^3$, the block inequality applies,
contradicting $2uC\ge(u+1)H$. [Bounding $4uD$ by a polynomial](../../PNP/PureBalanceAdvantage.lean)
gives the two middle rows.

There is a concrete obstruction to discarding the overlap premise in this
addition step. Split $A$ and $B$ each into equal halves. One bit selects
either $A_0\cup B_0$ or $A_1\cup B_0$. Each has hit difference zero.
The OR has hit difference $M/2$, violating the strict bound $2M/p$ when
$p\ge4$. There is uniqueness on $A$, and it is the wrong side. This
[example on the actual marked sets](../../PNP/PureBalanceUnrestricted.lean)
has no circuit size guarantee. In the unrestricted case put all $2^m$ assignments
in one block. If $2^mD\le K^2$, the original deterministic two-sided bound
applies to that disjunction. This proves the last row without adding gaps.

## The same lower-bound properties can exclude all NP predictors

Construct a second target using a [larger test class](../../PNP/PureHostileSignals.lean).
At budget $s$ allow $n+s$ input variables with both polarities and both
constants, at most $s$ monotone gates and existential projection of the last
$s$ variables. For $n\ge3$ and $s\le 2^n$,
$2(n+s)+2+s\le 2^{n+2}$. The
[description count](../../PNP/PureHostileSize.lean) still fits the existing
budget of $2^{b(n,s)}/2$ entries. The same integer discrepancy argument applies.

This catalogue includes every original monotone test. It also includes a
projection of any circuit with $a$ gates and $2a\le s$, at sufficiently
large prepared lengths, whatever the witness width. At most $a+1$ input pins suffice
to determine its output. [Remove unused certificate pins](../../PNP/PureHostileWidth.lean),
pad the certificate, and use both polarities at each gate. See the width and
room conditions in
[the unrestricted-width lemma](../../PNP/PureHostileUnbounded.lean).

Put $J=8(6n+19)(n+1)$. Under `Prepared n`, the
[finite estimates](../../PNP/PureHostileBudget.lean) exclude either bias
of size $1/(2K)$ for ordinary size $a$ against the original target when
$L(n,a)J\le K^2$, and for projected size $a$ against the second when
$2aJ\le K^2$. Exact projected computation even just on the layer
for the second target requires $K^2<16a(6n+19)(n+1)$.

Both targets satisfy [`Regular`](../../PNP/PureHostile.lean), including the
order, repeated comparisons, deterministic hardness and layer approximation
properties. Yet the second target and its complement are both outside
polynomial-size projections. No NP language can even correlate with it to
the stated threshold on arbitrarily large layers. This rules out an inference
from those common properties to an NP predictor. It leaves open the specific
question of prediction for the original construction. No pointwise comparison
of the two targets is needed.

## Counting negations with existential inputs

For any polynomial-size projection with size bound $a=a(n)$ the
[normal form](../../PNP/PureHostileProjection.lean) uses $Q=n+2(a+1)$
certificate bits, at most $2Q$ gates, and exactly one NOT. Compress the
witness to $a+1$ bits, then guess the complementary rails of these bits and
the $n$ ordinary inputs. A single NOT vetoes the OR of all pairwise conflicts.
A conflict-free assignment is pointwise below the genuine pair of rails.
Monotonicity makes this sound, and the genuine assignment gives completeness.
One NOT here imposes no uniqueness of witnesses.

Conversely, for [verifiers increasing in their certificate inputs](../../PNP/PureHostileOrder.lean)
it suffices to fix those inputs to all ones. Ordered polynomial projections
are exactly ordinary polynomial-size circuits. Zero-NOT projections coincide
with monotone polynomial-size circuits. Hence requiring one NP language
to admit the one-NOT form and to have **no** ordered projection is equivalent
to [the earlier nonuniform lower bound](monotone-lift.md). The
[formal implication and equivalence](../../PNP/PureHostileBarrier.lean)
leave that existential premise open.

For comparison, [Morizumi, section 2](https://arxiv.org/pdf/1504.06731#page=2)
uses existential guess inputs with a different gate basis.
[Theorem 1.3 of Kardeş](https://eccc.weizmann.ac.il/report/2026/354/download/#page=3)
concerns deterministic circuits. The projection results above use no lower bound
from either source. No priority claim is made.
