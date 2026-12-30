# What a long directed comparison already proves

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · BANDS and PACK · INTERVAL, LAYER, CYCLE

In the [binary circuit model](block-walks.md), let $L(f)$ be ordinary
circuit size and $\mathcal M_S$ the size-$S$ monotone tests. Throughout
a test may depend on the length, the target and the step. No efficient
procedure for choosing a test or a distribution is assumed.

**Takeaway.** For a monotone family, forcing linearly many positive-to-negative
steps against every polynomial test budget, at total directed loss below one,
is equivalent to a general superpolynomial circuit lower bound. In fact
one can then use two distributions on a **single** weight layer repeatedly.
Overlap between steps is completely unrestricted in this statement.
It identifies the strongest obligation of the method. It does not establish
that any NP family meets that obligation.

## 1. Extracting an ordered list of hard intervals

Fix a Boolean predicate $f$ and an integer statistic $w$ in $[0,n]$
such that each $[w\ge t]$ belongs to $\mathcal M_S$. The predicate need
not yet be monotone. An interval $[a,b]$ is **hard** if no single member
of $\mathcal M_S$ accepts every positive input of statistic at least $a$
and rejects every negative input of statistic at most $b$.

Take any sequence of distributions $P_0,\ldots,P_l$ with
$$
 \Pr_{P_{i-1}}[M=1]\le\Pr_{P_i}[M=1]+\eta_i
 \qquad (1\le i\le l,\ M\in\mathcal M_S),
 \qquad \eta_i\ge0,\quad\sum_i\eta_i<1 .
$$
Mark $k$ steps whose source is supported on positives and whose
destination is supported on negatives. No assumptions are made about
unmarked steps. Write $e_i=\sum_{j\le i}\eta_j$ with $e_0=0$.

**Theorem I.** There exist integers $0=a_0\le a_1\le\cdots\le a_k\le n$
such that each $[a_{i-1},a_i]$ is hard. In particular if no interval
of span less than $d$ is hard, then $kd\le n$. Span means $b-a$,
and a span of zero is permitted.

**Proof.** Start with $a=0$. Maintain
$\Pr_{P_i}[w\ge a]\ge 1-e_i$ after each step. At an unmarked step use
the cut $[w\ge a]$. At a marked step that cut still guarantees feasibility
of $a$. Choose the greatest $b$ with $\Pr_{P_i}[w\ge b]\ge1-e_i$.
It lies in $[a,n]$ since $1-e_i>0$. If $M$ separated $[a,b]$, then
$$
 \Pr_{P_i}[w\ge b+1]\ge\Pr_{P_i}[M=1]
 \ge\Pr_{P_{i-1}}[M=1]-\eta_i
 \ge 1-e_i
$$
by the support conditions. This contradicts maximality of $b$.
Record $[a,b]$, set $a=b$ and continue. The sum of the spans is at most $n$.

The same proof applies with $1$ replaced throughout by any fixed
$u\in(e_l,1]$ in the invariant. Only a boundary between feasible and
infeasible cuts is needed. [Lean](../../PNP/Bands.lean) proves
`Bands.extract` and `Bands.capacity` in the list model with integer losses.
Its `Stat` assumes the cuts and range. The proof of the real-weight
statement above uses no rounding. The Lean results stop at this section.

**Density consequence.** At most $\lfloor n/(d+1)\rfloor$ intervals can
have span greater than $d$. If all singleton intervals are easy, the
endpoints are strictly increasing. Taking alternate short intervals then
gives at least $\lceil(k-\lfloor n/(d+1)\rfloor)/2\rceil$ disjoint hard
intervals of span at most $d$ whenever the displayed count is positive.
If a singleton is hard it may be recorded repeatedly.

## 2. A short hard interval forces one hard layer

Now take $w(x)=|x|$ on $n\ge2$ bits and let $f$ be monotone.
Write $m_i(f)$ for the minimum monotone circuit size agreeing with $f$
on weight $i$ only. Use free constants and binary AND/OR. An arbitrary
ordinary size-$s$ circuit for $f$ gives
$$
 m_i(f)\le 2s+2n^3 .
$$
Indeed, track both polarities and on layer $i$ replace the complement of
each input bit by the test that the other $n-1$ bits have weight at least
$i$. Thresholds of any $n$ bits cost at most $2n^2$ by counting, including
constant cases. This replacement is required to work only on one layer.

**Lemma L.** Suppose $[a,b]$ has span at most $d$, and $m_i(f)\le m$
for $a\le i\le b$. Then a monotone separator in the sense of Theorem I
exists with size at most
$$
 K(n,d,m)=(d+2)^2 n^d (m+8n^2+1).
$$
This also gives a separator taking value zero below $a$ and one above $b$.

**Proof.** For $a\le i\le j\le b$ build $R_{ij}$ accepting every true
input at weight $i$ and rejecting every false input at weight $j$.
Use a layer circuit for $R_{ii}$. Denote by $x^{-h}$ the word with
position $h$ set to zero. Set
$$
 R_{i,j+1}(x)=
 \left[\sum_{h=1}^{n} R_{ij}(x^{-h})\ge n-i\right].
$$
For a true input at weight $i$, at least $n-i$ terms receive the
unchanged input. On a false input at weight $j+1$, clearing any of its
$j+1$ ones gives a false input at weight $j$ by monotonicity.
At most $n-j-1<n-i$ terms can accept. The recursion is used only for
$i<n$. Its size is at most
$n^{j-i}m+2n^2(n^{j-i}-1)/(n-1)\le n^{j-i}(m+4n)$ for $R_{ij}$.

Combine these tests as
$$
 [|x|\ge b+1]\ \lor\
 \bigvee_{i=a}^b
 \left([|x|\ge i]\land\bigwedge_{j=i}^b R_{ij}(x)\right).
$$
At weight $h$ in the interval a true input is covered by $i=h$.
For a false input the terms with $i>h$ fail their weight test and the
others fail at $j=h$. At the two tails the weight tests suffice.
There are at most $(d+1)(d+2)/2$ pair circuits, $d+2$ weight tests
and at most $(d+2)^2$ combining gates. These fit the stated budget.

The known fixed-width simulation in
[Kardeş, Lemma 5.1](https://arxiv.org/pdf/2612.00464v1)
starts with a general circuit. The layer version here takes arbitrary
separate monotone circuits with no promised behavior outside their
own layers. The bounds are nonuniform and the exponent depends on $d$.

**Finite implication.** If $k(d+1)>n$ and $S\ge2n^2$, then some hard
interval has span at most $d$. Within that interval at least one layer
requires monotone size strictly greater than
$$
 \frac{S}{(d+2)^2 n^d}-8n^2-1.
$$
Consequently $2L(f)+2n^3$ must also exceed this quantity. The same
reasoning applies to every disjoint short interval from Section 1.

## 3. The converse uses just two distributions

For any $n$-bit predicate define $\mathcal L_i=\{x:|x|=i\}$.
For a chosen integer $p\ge1$, let $T=8p^2(n+1)$ and $B\ge0$ be
an integer test budget.

**Lemma D.** If $m_i(f)>TB+2T^2$, there are laws $Y,Z$ on the true
and false points respectively of $\mathcal L_i$ with directed error
strictly below $1/p$ against $\mathcal M_B$.

Otherwise the [voting proof](vote.md) applies verbatim on the restricted
domain. Every pair of laws would admit a test with gap at least $1/p$.
Use initial unit weights on at most $2^{2n}$ pairs, $\alpha=1/(2p)$
and $T$ rounds. The same threshold combines the tests to agree on the
layer. The hypothesis excludes an empty class of positives or negatives,
since a constant would work. Only the voting argument, not a circuit
for a composition, is used.

On the fixed layer, the complement of every monotone test of size $S$ is
itself represented there by a monotone test of size at most $S+2n^3$.
Swap AND with OR, swap constants and complement the raw inputs using the
layer thresholds above. Thus with $B=S+2n^3$, the same two laws have
error less than $1/p$ in **both directions** at budget $S$. Taking
$p=2k$ for $k\ge1$, the length-$2k-1$ sequence
$Y,Z,Y,Z,\ldots,Y,Z$ has $k$ marked steps and total error below one.

Finally, for any $f$,
$$
 L(f)\le (n+1)\max_i m_i(f)+6(n+1)^3.
$$
Evaluate the layer circuits and use the exact weight as a selector.
A conjunction of $[|x|\ge i]$ with the negation of $[|x|\ge i+1]$
selects precisely layer $i$. All threshold and selection gates fit the
overhead. In particular an ordinary lower bound implies a hard layer.

## 4. Exact quantifiers

**Theorem E.** For any fixed monotone family $(f_n)$ the following are
equivalent.

1. $(f_n)\notin\mathsf{P/poly}$.
2. There is a fixed $c>0$ such that for every integer $A\ge1$, at
   arbitrarily large lengths $n$ there is a directed sequence as in
   Section 1 for $f_n$ with $S=n^A$ and $k\ge cn$.
3. For every two integers $A,h\ge1$, at arbitrarily large lengths $n$
   two laws on a common weight layer allow the alternating sequence in
   Section 3 with $S=n^A$, $k=n^h$ and total error less than one.

For 1 to 3 choose $p=2n^h$ and $B=n^A+2n^3$. If every layer had
$m_i(f_n)\le TB+2T^2$ eventually, the selector bound would be polynomial.
Thus Lemma D applies at arbitrarily large lengths. For 3 to 2 take
$h=1$. For 2 to 1 choose a fixed nonnegative integer $d$ with
$c(d+1)>1$. If $L(f_n)\le n^a$ eventually for some $a$, choose $A$
strictly larger than $d+\max(a,3)+2$. At large enough witness lengths
the finite implication in Section 2 contradicts the layer upper bound.

With strict margins the laws may also be taken rational by approximation
on the finite supports, because there are finitely many test functions.
The quantifiers do not require one pair of laws for every budget.
Monotonicity is used for 2 to 1. For comparison, parity on an increasing
chain has about $n/2$ drops with zero error and has small ordinary circuits.

**Implication for P versus NP.** Verifying item 2 for a single monotone NP
family would more than suffice. Section 2 shows exactly where a proof would
already have to control general circuits. Replacing the constant fraction
by a quantity tending to zero is not justified in this direction. See the
[polynomial-time construction](address-rate.md) for the cost of additive
losses in a related NOT-gate bound. No candidate in these notes is shown
to meet items 1–3.

**Lifting an arbitrary language.** Existence of a monotone NP family in
item 2 is equivalent to $\mathsf{NP}\not\subseteq\mathsf{P/poly}$.
For the remaining direction, given a language $L$ outside P/poly in NP,
use $2m$ input bits $(x,y)$. Above weight $m$ output one, below it output
zero, and on the middle layer output one exactly when $y=\bar x$ and
$x\in L$. On odd lengths take the constant zero. This family is monotone
because distinct middle-layer points are incomparable, and the input
checks and the original verifier put it in NP. Substitution of $(x,\bar x)$
would turn polynomial-size circuits for this family into such circuits for
$L$ with only $m$ extra NOT gates. The only layer that can be hard is the
middle one. Hence the two laws in item 3 can be confined to that layer.
This lifting does not claim that $\mathsf P\ne\mathsf{NP}$ by itself
implies the stronger circuit statement.
