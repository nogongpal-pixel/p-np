# A simultaneous collision for every suffix

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/888cb099f40be307833f8e9d33646212c75611c4/PNP) · HIERARCHY · [Phase 12](../records/2026-12-31-certificate-width.md)

## Statement

Fix a budget $d$. For each $i\le d$, observe every machine with
at most $i+3$ states and $i+3$ tape symbols at time $(n+2)^{i+1}$
on length $n$. Only the internal state is observed. No halt is
required at that time.

[`same_budget` and `same_dense`](../../PNP/PureSameClash.lean)
give one polynomial-time verifier $V$ independent of $d$.
After choosing $d$, there are a polynomial width $q_d$, a
projection $F_d\in\mathrm{NP}$ of $V$ at this width, and a
polynomial $H_d$. For every $k,m$ and $w\in\{0,1\}^m$ there
are two strings $u,v$ of length $H_d(k)$ with the following
properties for $x=uw$ and $y=vw$.

- $F_d(x)$ holds and $F_d(y)$ fails.
- $y\le x$ coordinatewise. Both words agree at positions $0$ through $k$.
- Every observation above gives the **same state on the two words**.

For $N=H_d(k)+m$, choose one pair per suffix. Their $2^{m+1}$
endpoints are all distinct. Any Boolean label constant on equal
observations and equal indicated prefixes therefore makes at
least $2^m$ errors at length $N$. For fixed $d,k$ the fraction
of errors is at least $2^{-H_d(k)}$. This estimate depends on $d,k$.

## Why a single pair suffices

[Refine the observations](../../PNP/PureSameObservation.lean) by
a single halting trial $A$ whose observed state determines each
of them. First take the finite rosters, clock each state test and
combine their answers. Relabeling the accept function of $A$
cannot change its transitions or its halting behavior. Take the
width from the [clock construction](time-diagonal.md) for the
clock of $A$. These choices depend only on $d$.

For the requested prefix length take
$R=k+2+|Q_A|+|\Gamma_A|$, and $H_d(k)=R+1+6(R+1)^5$.
For each labeling $a:Q_A\to\{0,1\}$, use the header of the
complement of the relabeled machine followed by $w$. Call the
state observed by $A$ there $h(a)$. The projection's answer on
that sample is precisely the complement of $a(h(a))$.

Start with the all-zero labeling and turn on the bit at the
currently selected state. The finite state set forces a repeat
within $|Q_A|+1$ selections. At the first visit that bit was
zero and it stays one after the update. Thus two comparable
[labelings](../../PNP/PureSameLabels.lean) $a\le b$ give
$h(a)=h(b)$ with opposite observed labels. The
[header bits](../../PNP/PureSameHeaders.lean) for the complements
respect the reverse order and both begin with $R$ ones.
All this applies with $w$ already fixed. The two headers themselves
may depend on $w$.

[Finite selection](../../PNP/PureSameCount.lean) over the list of
suffixes gives the distinct endpoints. The common suffix distinguishes
different pairs and opposite membership distinguishes endpoints of
one pair. [`Reads`](../../PNP/PureSameErrors.lean) is a semantic
condition, allowing an arbitrary Boolean function of the indicated
observations at each length. Any relabeling of the state of one
allowed machine satisfies it. One error per pair proves the count.

## An explicit P comparison

[`same_companion`](../../PNP/PureSameLimit.lean) provides, for
each $d$, a single $G_d\in\mathrm P$ that agrees with $F_d$ on
the same selected pairs for all $k,m,w$. Use the finite control
of $A$ to [select a flag](../../PNP/PureSameLimitRead.lean) in
the input header. At the [sample words](../../PNP/PureSameLimitCode.lean)
this flag contains exactly the complement label at the observed
state. A finite union combines the state tests and the appropriate
flag tests. Thus every allowed label makes $2^m$ or more
[common mistakes](../../PNP/PureSameLimitTogether.lean).
No global equivalence of $F_d$ and $G_d$ is needed.

The [fixed-language criterion](single-language-tests.md) keeps a
single NP language across all budgets. The new same-length and
suffix requirements strengthen a different part of the assertion.
Both $F_d$ and its P comparison are chosen after $d$.
