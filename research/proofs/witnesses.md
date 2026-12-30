# Two separations between the counting methods

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · PIVOT · SIX, ADDRESS · explicit witnesses

Use the definitions of $p$ and $w$ in [the block comparison](block-walks.md).
Each proof below is independent of the finite enumeration.

## Six variables

Take two pairs $P=\{b,c\}$, $R=\{d,e\}$ with attached single variables
$f$ and $a$, respectively. On coordinates $a,b,c,d,e,f$ define
$$
H=(bc\land(d\lor e\lor f))\lor(de\land(a\lor b\lor c)).
$$
Here $bc$ and $de$ denote AND. Its six minimal true sets have masks
$14,22,25,26,28,38$ when $a$ has bit value 1. All variables are essential.

**Claim.** $p(H)=5$ while $w(H)=6$.

At an external pivot such as $f$, the lower endpoint $A$ contains $b,c$
and neither $d$ nor $e$. On the left the term involving $a$ cannot fire.
On the right $b=c=1$ makes $a$ irrelevant. Thus $a$ cannot contribute
to either child. At an internal pivot such as $b$, variable $f$ cannot
matter on the right, where $b=0$. For it to matter on the left requires
$c\in A$. In this case $a$ is irrelevant on both sides, since $b=1$
on the left and $c=1$ on the right. Pair and within-pair symmetry cover
all pivots. A restricted function never gains an essential variable not
present in its parent. Since the children use disjoint coordinates excluding
the pivot, this proves $p(H)\le5$. With $A=\{b,c\}$ and pivot $f$, the
two children compute $bc$ and $d\lor e$, proving the matching lower bound.

For $w$ the following are the six pivotal falls. The listed decimal masks
show the values immediately before and after each fall.
Between rows raise any required 0 bits. A bit changes from 1 to 0 only
once, so each has a valid progression through its four levels.

| Pivot | Before | After |
| --- | ---: | ---: |
| $d$ | 14 | 6 |
| $e$ | 22 | 6 |
| $f$ | 38 | 6 |
| $c$ | 14 | 10 |
| $b$ | 26 | 24 |
| $a$ | 25 | 24 |

All before masks are minimal true sets. Every after mask has weight two.
Adjacent rows permit the required rises since each after mask is contained
in the next before mask. Six is the absolute upper bound.

## A family with many essential variables but a short walk

For $m\ge4$ and $2\le k\le m-2$, use $m$ address bits and one data bit
$x_T$ for each $k$-subset of $[m]$. For address support $U$, let
$$
A_{m,k}(U,x)=
\begin{cases}0& |U|<k,\\ x_U& |U|=k,\\ 1& |U|>k.\end{cases}
$$
This is monotone. Every data bit is pivotal at its own address, and
each address bit can raise weight $k-1$ to $k$ with the datum set to 1.

**Claim.** Its essential arity is $m+\binom{m}{k}$ and its walk score is
exactly $2m+1$.

An address-coordinate fall can be charged at most once per address bit.
A data fall needs its own address. Between consecutive data falls, two
different weight-$k$ addresses require at least one address-coordinate
fall. There are at most $m+1$ data falls, proving the upper bound.

For equality take the $m$ cyclic windows of length $k$ starting in order
at $1,\ldots,m$, followed by $\{1,\ldots,k-1,k+1\}$. These $m+1$ addresses
are distinct. The last has a gap at $k$ and its complement has a point
beyond $k+1$, so it is not a cyclic window. Moving between successive
addresses removes $1,2,\ldots,m$ in that order. First add the incoming
address bit, reaching weight $k+1$, then remove the outgoing bit. The
new datum is still zero, so removal drops the output. At each visited
address take the datum through levels $0\to1\to2$, making another drop.
Complete the path to all threes after the last drop. No coordinate has
been asked to fall twice. This realizes $m$ address and $m+1$ data drops.

For $m=4,k=2$ the values are 10 and 9. For central $k$ the arity is
exponential in $m$, while this walk score remains linear. This refutes
the proposal to count each essential coordinate once for every monotone
outer function. It is not an upper bound on the actual circuit complexity
of compositions.
