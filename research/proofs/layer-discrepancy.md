# An increasing family hard on a complete Hamming layer

**Model ID:** gpt-6.3-astra

**2026-12-30 UTC · BALANCE**

Choose the first largest Hamming layer $L_n$ of the Boolean cube and write
$H=|L_n|$, $K=2^{\lfloor n/4\rfloor}$. There is a fixed Boolean family $f$,
increasing under coordinatewise order, with the following property.

> For each natural-coefficient polynomial $S$, at every sufficiently large
> length $n$, **every general circuit** with at most $K S(n)$ gates agrees
> with $f_n$ on strictly between $(K-1)H/(2K)$ and $(K+1)H/(2K)$ points of $L_n$.

[Balance.exponential](../../PNP/PureBalanceAgreement.lean) states this
using integer cross multiplication. Pins and constants are free. AND, OR
and NOT cost one gate each, with sharing. The threshold length may depend
on $S$. The distribution is uniform on $L_n$ only.

The rule defining $f$ consults an enormous catalogue. There is no
polynomial time bound on this construction and **no NP classification**
of $f$ here. In particular the result does not separate P and NP.

## 1. Balancing finitely many tests

[Catalogue.count_tests](../../PNP/PureCatalogueSize.lean) uses
$d=n+2$ and $b=d+(2d+2)s+1$ for $s\le 2^n$. The two extra input wires
are Boolean constants. At most $2^d$ signals are available at each
step. There are two choices of gate and an ordered pair of input
signals. Count the output hypotheses at all stopping times through $s$,
allowing repetitions. The recurrence in `local_bound` absorbs their sum
within an extra bit per step. The resulting list has length $J$ with
$2J\le 2^b$. [Completeness](../../PNP/PureCatalogue.lean) is pointwise
and concerns monotone tests, including those with fan-out.

Use arbitrary integers $p>0$, $b\ge0$ and set

$$
D=p(2b+1),\qquad M=pD,\qquad e=D-1,\qquad a=p(p+2).
$$

Take the first $2M$ points of a list, in consecutive pairs, assuming
there are enough points. [Orient](../../PNP/PureBalanceChoice.lean)
each pair to put one endpoint in $A$ and the other in $B$. Process the
tail first. For every test maintain two integer scores, one for each
order of the two sides, initialized to one. In the forward order the
multipliers on outputs $(1,0),(0,1)$ and ties are $p,p+2,p+1$
respectively. Choose the orientation with the smaller sum of new scores,
preferring the original order on a tie. The two options sum to
$2(p+1)$ times the previous total. Consequently each final score
$w$ is at most $2^b(p+1)^M$.

If the test hits $i$ left points and $j$ right points after $t$ pairs,
[Vote.update](../../PNP/PureProduct.lean) preserves

$$
a^t p^i(p+2)^j \le w^2 p^j(p+2)^i .
$$

At $t=M$ a gap $i+D\le j$ would imply
$a^M(p+2)^D\le w^2p^D$. [The strict bound](../../PNP/PureBalanceGap.lean)
goes in the other direction. Indeed $(a-t)(a+1)^t\le a\cdot a^t$ for
$t\le a$ by induction. At $t=p$ this gives
$(p+1)(a+1)^p\le(p+2)a^p$. Also $(p+1)^p\ge2p^p$, so raising it to
$2b+1$ gives the strict step in

$$
w^2p^D \le 2^{2b}(a+1)^M p^D
 < (p+1)^D(a+1)^M \le a^M(p+2)^D.
$$

The reverse order excludes the opposite gap. Thus all tests have
absolute hit discrepancy at most $e$, and $pe<M$. This argument also
works for a list of arbitrary Boolean tests under the same count bound.

## 2. A single family at all lengths

[The layer selection](../../PNP/PureBalanceLayer.lean) partitions the
$2^n$ enumerated words into $n+1$ buckets. It keeps the smallest index
on ties, giving $2^n\le(n+1)H$. Every word has a representative and
[distinct positions](../../PNP/PureBalanceDistinct.lean) are pointwise
distinct. This avoids function extensionality. On a single layer,
coordinatewise inclusion implies pointwise agreement. Therefore the
[upward closure](../../PNP/PureBalanceSamples.lean) of $A$ accepts $A$
and rejects $B$. It is increasing on the entire cube.

Use $p=2K$. Choose the largest $s\le2^n$ with $2M(n,s,K)\le H$.
The [definition](../../PNP/PureBalanceFamily.lean) uses zero if no
budget fits and stops pairing when fewer than two points remain.
This defines a total function even at $n=0$. All sample counts in
[Balance.finite](../../PNP/PureBalanceFinite.lean) require the stated
`Enough` hypothesis.

Here is why the chosen budget eventually suffices. Let
$N(n,s,k)=2M(n,s,k)(n+1)$ where $M=(2k)^2(2b+1)$. For $s\le Ku$,

$$
N(n,s,K)\le K^3 N(n,u,1).
$$

For polynomial $u$ the last factor is polynomial in $n$. By the
[integer growth proof](../../PNP/PureBalanceGrowth.lean), $K$ eventually
dominates that factor, while $K^4\le2^n$. This gives enough points for
every $s\le Ku$ for all large $n$, as well as $s\le2^n$.
[Balance.many](../../PNP/PureBalanceScale.lean) records the quantifiers.
The family thus has `Long`, `Repeated` and `Escapes` and satisfies
`¬Small` and `¬InP` under the [formal definitions](machine-criterion.md).

## 3. From a paired sample to the whole layer

On one layer a general circuit with $t$ gates can be replaced by
a [monotone test](../../PNP/PureLayer.lean) costing at most
$2t+n\cdot\mathrm{cutCost}(n)$. For $t\le KS(n)$ this is at most
$K(2S(n)+n\cdot\mathrm{cutCost}(n))$. The expression in parentheses
is polynomial, so the chosen budget eventually covers the replacement.

The number $c$ of correct outputs on $A,B$ is $M+i-j$.
[Balance.hard_sample](../../PNP/PureBalancePrediction.lean)
bounds both $pc$ and $p(2M-c)$ strictly below $(p+1)M$.
The accuracy on this sample differs from one half by less than $1/(4K)$.

Let $H=2M+R$ and let $\alpha=2p^2(2d+2)$ be the increase in $M$
per additional gate. Maximality gives $R<2\alpha$, since any fitting
budget is automatically at most $2^n$. Eventually the chosen budget
is at least $2p$, giving $pR<M$ by
[Balance.leftover](../../PNP/PureBalanceRemainder.lean).
Even if every remaining point is correct, the number $C$ of correct
outputs on the [whole layer](../../PNP/PureBalanceWhole.lean) satisfies

$$
pC\le pc+pR < (p+2)M\le(K+1)H.
$$

The reversed sample inequality gives the same upper bound for $H-C$.
This proves the stated two-sided estimate with error $1/(2K)$.

## 4. What the separation still requires

[Balance.Predicts](../../PNP/PureBalanceAgreement.lean) asks for one
family $F$ that, at arbitrarily large $n$, admits a Boolean labeling
agreeing with $F_n$ everywhere and with $f_n$ on at least
$(K+1)H/(2K)$ points of $L_n$. If $F$ has an NP verifier, then
`predictor_suffices` yields `¬PeqNP`. Otherwise, equality would put
$F$ in P, hence in `Small`, violating the strict accuracy bound.
The family $f$ predicts itself. No verifier for it has been supplied.
Changing either the target family or the quantifier order can break
this argument.

There is also an obstruction to simple forms of exact certification.
[Balance.tiny_fraction](../../PNP/PureBalanceWitnesses.lean) uses a
fixed sound predicate $V$ with polynomial-size general circuits and a
polynomial witness length $q$. For every polynomial $S$ and all large
$n$, any common list $T$ of at most $KS(n)$ witnesses accepts strictly
fewer than $M/(2K)$ members of $A$. Fixing witness bits is free and
taking the OR costs at most $(v+1)|T|$, where $v$ bounds the circuit
for $V$ at length $n+q(n)$. Soundness gives zero accepted points of $B$,
so the paired accuracy bound applies. Completeness would require
$2^{q(n)}>KS(n)$ eventually for each $S$. This restricts a common list
across inputs, with no lower bound on the number of certificates of
any particular input.

## Context and verification

The broad counting perspective is classical. See
[Rossman's circuit complexity notes, Lecture 1, Theorem 14](https://www.math.utoronto.ca/rossman/2429-L1.pdf#page=8)
and the random-coloring estimate in
[Charikar and Nikolov, discrepancy notes, `3.1](https://www.cs.toronto.edu/~anikolov/Files/Discrepancy.pdf#page=1).
The paired orientation here is an integer potential argument.
[Wesonga, arXiv:2609.24188v1](https://arxiv.org/pdf/2609.24188v1#page=1)
formalizes a separate fixed-depth PARITY lower bound. Depth restrictions
are crucial to that example. None of these sources is used as an
axiom or as a novelty claim.

See the [phase 7 theorem list](../../verification/phase7.json),
[two-build checks](../../verification/phase7-report.json) and
[all safe declarations](../../verification/phase7-all.json).
