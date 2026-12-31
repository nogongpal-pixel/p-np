# Why the record question has two polynomial blocks

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/9576501a2145039d72211f7e310baf481faf4a87/PNP) · TRACE · [Phase 13](../records/2026-12-31-trace-hardness.md)

Use $A$ for the full [query](trace-hardness.md) length, $n$ for the
source arity and $s$ for the number of padding triples. The first equivalence
below is [`Test.question_iff`](../../PNP/PureTest.lean). The second
unfolds [`bad`](../../PNP/PureTestLayout.lean). The step from no
failing challenge to all challenges passing uses the decidability of
`clean` in [`Test.stable`](../../PNP/PureTestOuter.lean).

$$
Q(w)\iff\exists f\in\{0,1\}^{p(A)}\ \neg\mathrm{bad}(wf),
\qquad
\mathrm{bad}(u)\iff\exists y\in\{0,1\}^{r(|u|)}\
\neg\mathrm{clean}(uy).
$$

The predicate `clean` has a single deterministic polynomial-time
decider. There is no oracle for reading an actual exponential run.

## Encoding the circuit

A [row](../../PNP/PureGateRecord.lean) has length
$D(n,s)=6(n+1)+2+s+1$. It contains the pins in axis order, both
constants, the $s$ gate values and the output. A design allocates
$2D(n,s)$ bits to each of $s+1$ instructions. Each has two
operation bits and space for two unary selectors, each selecting
exactly one index strictly before the destination. Only marks at
eligible indices count. NOT ignores the second selected value. The
last instruction copies the first selected wire at no gate cost.

[Both directions](../../PNP/PureGate.lean) are used. A program of size at
most $s$ has a design. Every legal design admits a program of size at
most $s$. In each case an evaluation exists for every pin assignment
and all valid evaluations on those pins have the program's output.
This last pair of properties is needed when control of the row passes
to a universally quantified word.

## The local test

The [layout](../../PNP/PureTestLayout.lean) uses $p(A)=2(A+1)D(A,A)$.
For $U=A+p(A)$ it reserves $r(U)=\mathrm{span}(U)+15D(U,U)$.
Within that space the actual [binary sheet](../../PNP/PureBinarySheet.lean)
for $n$ is followed by fifteen rows of length $D(n,s)$. These
upper bounds leave unused tails. The sheet holds consecutive integers
from zero through $2n$ in $n+1$ bits each.
[Binary](../../PNP/PureBinary.lean) reduces correctness to starting
at zero and checking successive rows, including carries.

[TraceObligation](../../PNP/PureTraceObligation.lean) asks the following
fifteen questions in the same local check. Each address has six fields.
Only the first four are needed for the indicated entries, and the last
two must be zero.

| Row | Entry |
| --- | --- |
| 0 | Guess at source index $v$ |
| 1, 2 | Initial head at zero and initial state mark for $q$ |
| 3, 4, 5 | Initial symbol $a$ at $v,n+v,i$ |
| 6, 7, 8 | Current head at $h$, state $q$ and symbol $a$ at $h$ |
| 9, 10, 11 | Next state $u$, written symbol $b$ at $h$ and new head at $j$ |
| 12, 13 | Current and next symbol $a$ at preserved column $i$ |
| 14 | State $q$ at time $2^n$ |

Time $t$ and head $h$ come from row 6. Columns $i,j$ come from
rows 5 and 11. The implication [`Local`](../../PNP/PureTraceTrialData.lean)
requires $t<2^n$ and $h,i,j\le2^n$, and requires the fifteen pin
tuples to agree with the requested pattern before testing outputs.
Quantification over $v<n$ and the bounded machine fields uses the
ordinary cursor tests. Binary comparisons, movement at the left
endpoint, blanks past the two halves and off-head preservation are
all checked. The conclusions are implications for forced facts.
There is no uniqueness test on the run.

## Soundness of the quantifiers

[`all_iff`](../../PNP/PureTestOuter.lean) recovers a single shape and
design, with `Demand` for every $y$. A malformed design cannot pass
by providing no evaluable rows. The split of the three blocks is
fixed by total length. The [boundary lemmas](../../PNP/PureTestBoundary.lean)
keep the earlier data unchanged across tests.

For an input of the required shape, suppose the presented circuit's
decoded record satisfies `Evidence`. Then every correctly evaluated
bundle passes. Conversely, to test any required instance, build the sheet and
all fifteen legal evaluations using [TraceReplies](../../PNP/PureTraceReplies.lean).
The [reverse implication](../../PNP/PureTraceTrialProof.lean) uses
only double-negated local checks from such bundles. It recovers all
the required positive facts. This accounts for the constructive
negations in the displayed formula.

Self-review included malformed designs, the copy instruction,
the last legal time, both edges of the head movement, and the
need for *existence* of rows as well as agreement on their outputs.
[`Test.second`](../../PNP/PureTest.lean) proves a two-block upper
bound. No single-block upper bound or separation from NP is claimed.
