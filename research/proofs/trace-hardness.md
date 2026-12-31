# From a positive record test to exponential circuit hardness

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/9576501a2145039d72211f7e310baf481faf4a87/PNP) · TRACE · [Phase 13](../records/2026-12-31-trace-hardness.md)

## Result and scope

[Assertion](../../PNP/PureAssertion.lean) proves within the project model

$$
\mathsf{PeqNP}\ \Longrightarrow\
\exists F\in E,\ \exists K>0,\ \exists H,\ \forall m\ge H,\
 \forall C\text{ computing }F_m,\quad 2^m<|C|^K.
$$

Here $E$ uses one deterministic machine with clock $2^{cm+d}$ for fixed
natural numbers $c,d$. The circuit basis is binary AND, binary OR and
unary NOT, with constants and fan-out free. The theorem applies to
each circuit at each length, with no need to choose a sequence of circuits.
A failure of this conclusion implies separation. Neither that failure
nor the antecedent has been proved. See the [source comparison](trace-sources.md)
for Cook's Proposition 3 and its stronger premise.

## A fixed query

Let $x$ have length $n$. The data for the machine are $x0^n$, including
any header bits in $x$. The observed time is $2^n$. A record circuit
has six fields of $n+1$ bits each. Its output is one bit, interpreted
by [TraceTest](../../PNP/PureTraceTest.lean) as an entry in a positive
tableau. These entries must obey the [run clauses](universal-language.md)
with all guessed bits zero. A true answer bit at the last time suffices,
even if the state has no halt flag. Extra marks are allowed subject to
the clauses. The exact record of an accepting run is always valid on a
well-sized machine header.

The language [`Question`](../../PNP/PureTraceQuestion.lean) accepts a word
of length $3(2n+s)$ for $s>0$ if the first marked third slot occurs at
triple $2n$, the first $n$ middle slots encode $x$ with a fitting unary
header, and some record circuit of size at most $s$ passes. A header
with parameter $R\ge2$ occupies $R+1+6(R+1)^5\le n$ positions.
When using a genuine machine we also assume `Legal M R`, including
bounds on its state and symbol lists. The unary marker by itself
does not enforce these bounds. On malformed descriptions the local conditions
still define the answer. A positive on a genuine description implies
acceptance by that machine. No assumption of uniqueness of state marks
is needed for this direction.

On the particular word `encode (fullInput x) s` this query is equivalent
to `Reports x s`. The latter quantifies over pointwise copies of $x$.
This avoids any identification of Boolean functions by extensionality.
[The two-block test](trace-query.md) gives `Test.second`. Under
`PeqNP` the inner NP predicate, its complement and then the outer
projection are in P. This proves the premise `InP Question` used below.

## A clock and its own header

Suppose a deterministic decider for `Question` has polynomial clock $T$.
[ExTimeClock](../../PNP/PureExTimeClock.lean) models the machine asking
the negated question with $s=2^{\lfloor u/d\rfloor}$ on a word of
length $u$. The preparation of padding, simulation on triples and
the decider have combined bound

$$
7(u+s+1)^2 + T(3(u+s))+1.
$$

[Growth](../../PNP/PureExTimeGrowth.lean) and the clock lemma give
fixed $D,H,C$ such that for every $d\ge D$ the time is at most
$2^{\lfloor u/2\rfloor+C}$ everywhere and at most $2^{\lfloor u/2\rfloor}$
for $u\ge H$. Each $d$ has its own finite machine. The finite cap
on its table is chosen after fixing that machine.

Set $u=2n$ and supply $x0^n$. Once $n$ is large enough, take any $x$
beginning with the machine's own header. Its result at $2^n$ is
equivalent to the absence of a report. A report implies acceptance,
hence implies its own negation. Thus there is no report. The machine
accepts, its exact record is valid and **every** valid positive record
requires more than $2^{\lfloor 2n/d\rfloor}$ gates.
[`exponential_tail`](../../PNP/PureExTime.lean) proves this for all
large $d$, with a single fixed prefix for each chosen $d$.

On the same principle [`timed_polynomials`](../../PNP/PureTraceTimed.lean)
handles the budget $g(2n)$ for every positive polynomial $g$.
In that version the resulting machine has a polynomial clock. Its
identity can change with $g$. The [compact transfer](trace-addresses.md)
uses a linear budget on just one such machine.

## Obtaining one hard language

For the exponential budget, fix one $d>0$, one resulting machine and
its header. The [raw address language](../../PNP/PureTruthRaw.lean)
on $m$ bits takes $n=\lfloor m/12\rfloor$. It reads the exact record
for the header filled out by zeros to length $n$, followed by the zero
second half. [Fixing unused pins](../../PNP/PureTruthTransfer.lean)
turns an $m$-bit decider circuit into the required record circuit.
For sufficiently large $m$ its size $v$ therefore satisfies

$$
2^{\lfloor 2\lfloor m/12\rfloor/d\rfloor}<v,
\qquad 2^m<v^{12d}.
$$

[Truth](../../PNP/PureTruth.lean) checks the rounding also between
successive multiples of 12. For $m\ge12$, the first $6(n+1)$ input
positions hold all six fields. Any remaining suffix is ignored. There
is no assumption on circuit uniformity.

To bound the time in this proof, [AbsentTest](../../PNP/PureAbsentTest.lean)
defines an NP language of padded packets. For $m\ge6$ the negative answer
is certified by recording forced facts through the addressed time and
leaving the requested fact unmarked. [Actual](../../PNP/PureActual.lean)
checks the exact equivalence including tags and irrelevant coordinates.
The proof uses true run propagation in one direction and a genuine run
in the other. It has no requirement that the addressed run accept.

For $m<6$ the negative predicate accepts the packet outright. Thus
[AbsentRead](../../PNP/PureAbsentRead.lean) obtains precisely the
complement of the raw language trimmed to $m\ge6$. Under `PeqNP` that
packet test is in P. Pulling back the fixed header and $2^m$ padding
puts the trimmed language in $E$. Small lengths cannot affect its
eventual circuit lower bound.

## Review

Self-review checked the choices of time, unary budget and machine,
the universal quantifier over all positive records, and which
assumptions the time argument uses. The construction also proves
that under equality this hard language lies **outside NP**. No
unconditional NP lower bound follows. If every $E$ language instead
admits, for each $K>0$, circuits with $|C|^K\le2^m$ at arbitrarily
large $m$, `gap_of_recurrence` gives separation. This last premise
is open in the project.
