# A concentration bound when coordinates can be reused

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · PACK · COVER · unconditional obstruction

Consider any [directed sequence](intervals.md) for a monotone Boolean
predicate $f$ on $n\ge1$ bits. Write $\epsilon=\sum_i\eta_i$.
The estimate below allows any total error. In particular it is useful for
$\epsilon<1$. Identify a word with its set of ones. No circuit-size
hypothesis on $f$ is made.

Mark $k$ true-to-false steps at times $0<i_1<\cdots<i_k$. Write
$i_0=0$, $P^{(j)}=P_{i_j}$, so the $j$th segment starts with $P^{(j-1)}$
and ends immediately after its marked step. Supports, coordinates and
random choices can overlap arbitrarily between segments.

For each segment choose any family $\mathcal A_j$ of at most $m$
subsets of $[n]$. These anchors need not be drawn from the sequence.
For $0\le d\le n$ define
$$
 g_j(X)=\max\left(\{|X|\}\cup
          \{|a|+d+1:a\in\mathcal A_j,\ a\subseteq X\}\right),
 \qquad
 B_d(n)=\sum_{r=0}^d\binom nr .
$$
The difference $g_j(X)-|X|$ equals $d+1$ on an anchor. It is at least
$d+1-r$ within $r\le d$ upward additions of one.

**Theorem COV.** If the test budget satisfies
$$
 S\ \ge\ 2n^2+(n+1)m B_d(n)+1,
$$
then
$$
 \sum_{j=1}^k\mathbb E_{X\sim P^{(j-1)}}[g_j(X)-|X|]
 \ \le\
 \mathbb E_{P^{(k)}}|X|-\mathbb E_{P^{(0)}}|X|+
 (n+d+1)\epsilon
 \ \le\ n+(n+d+1)\epsilon .
$$

**Proof.** Fix one segment and suppress $j$. Let $P$ be its starting
law, $Y$ its positive law immediately before the marked step, and $Z$
its negative law immediately afterwards. Form a monotone test $U$ by
OR of the containment tests $[a\cup D\subseteq X]$ over
$$
 a\in\mathcal A,\qquad D\subseteq[n]\setminus a,\qquad
 |D|\le d,\qquad f(a\cup D)=1 .
$$
This is a nonuniform choice of at most $m B_d(n)$ terms. It does not
call $f$ as a gate. By monotonicity $U$ rejects every negative input.

For $1\le t\le n+d+1$ use the two monotone tests
$$
 T_t(X)=[g(X)\ge t],\qquad
 V_t(X)=[|X|\ge t]\lor U(X).
$$
The first is the OR of the weight threshold with the containment
tests for anchors having $|a|+d+1\ge t$. Each containment test uses at
most $n$ gates. With the ORs, the two individual costs fit $S$.
Thresholds beyond $n$ are constant zero.

On a positive input $X$, $T_t(X)\le V_t(X)$. Indeed, if $|X|<t$ but
$T_t(X)=1$, an anchor $a\subseteq X$ has $|a|+d+1\ge t$, whence
$|X\setminus a|\le d$. The term corresponding to this very $X$ occurs
in $U$. On a negative input $V_t(X)$ equals $[|X|\ge t]$.

Telescope the directed comparisons for $T_t$ from $P$ to $Y$ and
use $V_t$ only for $Y$ to $Z$. With $e$ the total error of this segment,
$$
  \Pr_P[g\ge t]\le \Pr_Z[|X|\ge t]+e.
$$
The inequality also holds when $P=Y$. Summing the tails of these
bounded integer random variables gives
$\mathbb E_P g\le \mathbb E_Z|X|+(n+d+1)e$.
Subtract $\mathbb E_P|X|$ and sum over segments. The intermediate
weight expectations cancel and each error is charged at most once
per threshold. This proves COV.

## Quantitative restrictions

Let $C_{m,r}(P)$ be the maximum mass under $P$ of the union of at most
$m$ sets of the form $\{X:a\subseteq X,\ |X\setminus a|\le r\}$.
For fixed $0\le r\le d$ choose the anchors separately for each law.
Then
$$
 (d+1-r)\sum_{j=1}^k C_{m,r}(P^{(j-1)})
 \le n+(n+d+1)\epsilon .
$$
For $r=0$ this measures the mass of the $m$ most likely points.
In particular if each segment starts on at most $m$ points, then
$k\le (n+(n+d+1)\epsilon)/(d+1)$.

Suppose $k\ge c n$ for fixed $c>0$, $\epsilon<1$, and consider any
fixed exponent $b\ge0$, radius $r$ and desired average $\delta>0$.
Choose $d\ge r$ with $d+1-r>3/(c\delta)$, and then choose a fixed
$A>b+d+3$. For large $n$, budget $S=n^A$ suffices for
$m=\lfloor n^b\rfloor$. The average of $C_{m,r}$ over segment starts
is then less than $\delta$. The first start is $P_0$, so this describes
all but the last of the marked negative laws, up to one endpoint.
It excludes a bound by a **single** polynomial on those support sizes
across every budget. The exponent $A$ is chosen after $b,r,\delta$.

For positives use the reversed sequence with every bit complemented
and the monotone predicate $f^*(X)=1-f([n]\setminus X)$. Each reversed
test comparison follows by dualizing a monotone test, with the same
size and directed error. This yields the downward-neighborhood version
for the positive laws, with the analogous endpoint convention.

## Limits

The estimate controls mass near a family of explicitly enumerable
anchors. It does not bound the support of a succinct random process by
its circuit description size. A distribution can place little mass on
any polynomial list and still be easy to describe. No lower bound for
ordinary circuits follows from diffuseness alone.

For comparison, [the sparse component estimate](sparse-fibers.md) assumes
a single nondecreasing rank and counts flat edges along random chains.
COV assumes directed errors of small tests and allows different anchors
at different steps. Neither argument requires a partition into disjoint
blocks. [The interval equivalence](intervals.md) explains why removing
these hypotheses would leave the main circuit difficulty.
