# Fixed resources, finite windows and the uniform problem

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · CLOCKS · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/53add5d8bdec5057861cdfddcaa87e56da3dc93c/PNP) ·
[Public theorem report](../../verification/phase9-report.json) · [Machine model](machine-criterion.md)

## The open arithmetic condition

The [predicate](../../PNP/PureWindowBudget.lean) `trial e k d b` returns
a Boolean. This **unproved** condition implies `¬PeqNP`.

$$
\exists e,k\ \forall d\ \exists b\quad \mathrm{trial}(e,k,d,b)=1.
$$

The four variables range over natural numbers. A budget $d$ allows $d+3$
states, $d+3$ symbols and time $(n+2)^{d+1}$. The verifier uses budget $e$
and exactly $q(n)$ witness bits, where $q$ is the polynomial expression
decoded from $k$. Every polynomial frame is dominated at every length,
including length zero, by some such budget. This follows by induction on
sums and products, with $c\le 2^c$ for a constant. Larger clocks preserve
the result of a halted run. Witness lengths are encoded **exactly**.

A true bit means some permitted verifier on the window through $b$ produces
a table of answers which no permitted deterministic decider matches there.
The same machine must work for every length in a given window. The verifier
and table can change after $d$ and $b$ have been chosen. Only the resources
$e,k$ are fixed across all tests. This differs from changing the language
after an arbitrary finite list with no control over the verification
resources, which [succeeds even for threshold languages](clocked-diagonals.md).

## What the bit checks

A [frame](../../PNP/PureWindow.lean) consists of a common bound on the
finite control and tape alphabet, and a natural-coefficient polynomial clock.

* $D(s,b,F)$ requires a machine in frame $s$ halting on **all** words of
  length through $b$ and deciding $F$ there.
* $N(r,q,b,F)$ requires a machine in frame $r$ halting on **all** words of
  length through $b+q(b)$, even malformed words. For each $n\le b$ and $x$
  of length $n$ the answer for $F$ is positive exactly when some $y$ of
  length $q(n)$ makes the machine accept the concatenation $xy$.
  No stopping or correctness requirement on longer words is imposed.

[Finite rosters](../../PNP/PureRoster.lean) contain legal machines with
the indicated size bounds. A representative preserves the output and
halting flags on every input and at every time, even for control lists
with repetitions. The construction enumerates finite descriptions under
[an explicit code bound](../../PNP/PureIndexBound.lean). Its magnitude can
be enormous. There is no efficient-enumeration claim.

[Boolean word tests](../../PNP/PureWindowTest.lean) respect pointwise equality.
[`fails_iff` and `passing_iff`](../../PNP/PureWindowBit.lean) give both meanings of
the bit. A one is equivalent to $\exists F,\ N(r,q,b,F)\land\neg D(s,b,F)$.
A zero is equivalent to $\forall F,\ N(r,q,b,F)\to D(s,b,F)$.
The proof verifies the predicate for all parameters. No large instance
was evaluated to establish an asymptotic claim.

## Why the finite test suffices

Suppose every NP language were in P. Fix a verifier frame and the width
polynomial. Only [finitely many codes](../../PNP/PureWindowCode.lean)
are needed for the truncated verification behaviors. For each code, if
its partial validity condition fails by some length, any earlier usable
table has a deterministic realization within one common bound by
[finite lookup](../../PNP/PureLookup.lean). If it stays valid, it gives
a fixed NP language, which by assumption has a decider. The intermediate
`FitsCode` only requires halting through $b$. This is enough in the stated
direction and does not relax the actual test.

[Pool these bounds](../../PNP/PureWindowPool.lean) by adding the state limits
and adding the polynomial clocks. Halting is absorbing. The argument
under double negation avoids deciding validity of arbitrary codes. One
common decider frame dominating every finite table cannot be ruled out.
This contradicts the proposed gap. Conversely, a fixed NP language outside
P supplies fixed verifier resources. For each decider frame the existence
of a window on which it fails cannot be refuted. The
[fixed-language lemma](../../PNP/PureWindowFixed.lean) combines obstructions
for finitely many candidate codes, with no compactness axiom.

Write `Witness` for $\exists F,\ \mathrm{InNP}(F)\land\neg\mathrm{InP}(F)$.
The precise [phase 9 implications](../../PNP/PureWindowGap.lean) in the
project notation are as follows.

| Term | Meaning or result |
|---|---|
| `Arithmetic` | The displayed positive condition at the top |
| `BitGap` | As above with $\neg\neg\exists b$ in place of $\exists b$ |
| `Obstruction` | $\exists e,k\ \neg\exists d\ \forall b,\ \mathrm{trial}(e,k,d,b)=0$ |
| `FiniteGap` | The frame version of `BitGap` with polynomial $q$ |
| `Persistent` | $\exists e,k\ \forall d\ \neg\neg\exists a\ \forall b\ge a,\ \mathrm{trial}(e,k,d,b)=1$ |
| `Spans` | Fixed $e,k$. For all $d,i,f$ there is a $b>i$ giving only ones for $j\le d$ throughout $[b,b+f(b)]$ |

[The budget lemmas](../../PNP/PureWindowBudget.lean) and
[the tail argument](../../PNP/PureWindowSpan.lean) prove

* `Arithmetic ↔ Spans` and `Arithmetic → BitGap`.
* `FiniteGap ↔ BitGap ↔ Obstruction ↔ Persistent`, as pairwise equivalences.
* `Witness → Obstruction → ¬PeqNP` and `¬¬Witness ↔ ¬¬Obstruction`.

Classically these are separation tests. The constructive results in this
revision keep double negations as displayed. One cannot cite
`arithmetic_necessity` here as a proof of `Witness → Arithmetic`.

## Cutoffs, reversals and intervals

[Lookup](../../PNP/PureWindowShort.lean) realizes any pointwise Boolean
table through $b$ in $2^{b+1}+2$ states, three symbols and time $n+1$.
Thus a true bit forces $d+3<2^{b+1}+2$. Increasing $d$ pushes possible
hits beyond any prescribed cutoff. Hardness for the larger budget implies
hardness for the smaller one on that same window.

A hit at window $a$ can be lost at $b\ge a$ if a locally valid verifier
fails to halt in the wider test. If it survives, its answers on the earlier
window stay unchanged, so a decider matching the extended table would
already match the earlier one. Thus each true-to-false
[reversal](../../PNP/PureWindowReversal.lean) strictly decreases the number
of active verifier entries. An ordered sequence of nonoverlapping reversal
intervals has length at most the initial roster size. The decider budget
must be unchanged within each interval but can vary between intervals.

The active count is nonincreasing, and the existence of a final constant
tail holds under double negation. At such a cutoff every survivor defines
a globally legal NP language. For `Spans` one may instead start at an
actual hit beyond the requested threshold and look through $b+f(b)$.
If the stock drops, move to a new hit beyond that window. The available
number of entries decreases. Induction yields the full requested interval
with one surviving verifier and no double negation.

## Why resources must be fixed

Here take no certificate, clock $n+1$ and a cap $c(b)$ depending on
the window. Call local agreement with that budget `Local`.

1. [With $c(b)=b+4$](../../PNP/PureWindowLoose.lean) a length-only language
   and its complement, both outside NP, satisfy `Local` for every $b$.
   The [prefix machine](../../PNP/PurePrefix.lean) uses three symbols.
   Against each fixed decider frame both eventually fail every decider test.
2. If $c(b)=o(b)$ and one fixed language satisfies `Local` for **every
   sufficiently large** $b$, it is in P. No monotonicity of $c$ is needed.
   A machine with $u$ states becomes a [finite reader](../../PNP/PureWindowLooseClock.lean)
   with at most $2u+3$ states on the window. Until the first non-right move
   on an input symbol, the preceding state and bit suffice. After such a
   move one further step has to halt on that shortest prefix. It cannot
   depend on the unread suffix. Two readers agreeing through $b$ agree
   globally if their [state counts sum to at most $b+2$](../../PNP/PureWindowLooseCuts.lean).
   For adjacent large windows this follows from the sublinear cap.
   [Chaining](../../PNP/PureWindowLooseBound.lean) gives one fixed reader.
3. For nondecreasing $c$, [unbounded growth is necessary and sufficient](../../PNP/PureWindowLooseSparse.lean)
   for the existence of such an outside-NP pair passing together on arbitrarily
   late windows against every fixed frame. With $c$ also sublinear, **given
   $c$ and a function $f$ first**, one can choose a single pair having
   arbitrarily late joint successes throughout $[a,a+f(a)]$ and arbitrarily
   late [joint failures](../../PNP/PureWindowLooseIntervals.lean) throughout
   $[a,(j+1)a]$ for every $j$.

These interval results include the explicit cap
$4+\ell^{\circ(j+1)}(b)$, where $\ell(b)=\lfloor\log_2(b+1)\rfloor$,
for [every fixed $j$](../../PNP/PureWindowLooseLog.lean). In item 3
the pair can depend on $f$. For one pair with arbitrarily late failures,
choosing the distance to the next failure at each start would prevent
the stated successes. The order of these quantifiers differs from `Spans`.
None of the finite-reader bounds here are asserted for arbitrary polynomial
clocks or nonzero certificates.
