# A linear-time scan has a logarithmic excess

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/9576501a2145039d72211f7e310baf481faf4a87/PNP) · SHARP · [Phase 13](../records/2026-12-31-trace-hardness.md)

Fix the [scan machine](../../PNP/PureSharpScan.lean) with five
states and four symbols. On inputs of positive length $u$ the machine
marks the first symbol and attempts a left move. Remaining at the
left boundary lets it see the mark again. Thereafter it alternates
between erasing a mark and marking the next input symbol. It reaches
success at time $2u+1$. Failure is absorbing.

Use the header with cap five. Put $w=\lfloor\log_2(2n)\rfloor$ and
consider length-$n$ words $x$ starting with that header. The actual
machine input is $x0^n$. At $n\ge5$ the time $4n+1$ fits under $2^n$.
For each such $x$, the minimum size $S(x)$ of a circuit for a valid
positive record has the following bounds, by
[`Scan.sandwich`](../../PNP/PureSharpLimit.lean).

$$
2n+4+2w+\lfloor\log_2(w+1)\rfloor
  \le S(x)\le 2n+517(w+3)+2.
$$

The upper circuit works for **all** such $x$ of a given length.
The assertion about each $x$ is vacuous below the header length.
All sufficiently large lengths have such words. These are bounds
on record circuits, with no lower bound on the cost of deciding
the scan's language.

## Lower bound for every positive record

[An extra mark](../../PNP/PureSharpCrash.lean) can allow a combination
of facts which is absent in the real run. The local implications
still propagate it. For this machine certain such combinations reach
absorbing failure, contradicting the final condition. In particular
[`probe_exact`](../../PNP/PureSharpFacts.lean) forces the head at time
$2i+1$ to be at $i$ through the relevant part of the sweep. This
gives an identity matrix on the square with $2^w$ rows and columns.
The argument requires no uniqueness of run data as an assumption.

[Single-pin tests](../../PNP/PureSharpSingle.lean) require both low tag
bits and each of the $n+1$ time and $n+1$ column pins. The identity
square gives a second charge for $2w$ pins. Each of these pins is
sensitive at both of two diagonal inputs which disagree there.
The [accounting](../../PNP/PureSharpLedger.lean) keeps the determining
pins and these additional occurrences in separate lists.
[At a binary gate](../../PNP/PureSharpArity.lean), an operand already
needed by the continuation can require an extra entry. For operands
seen only through the gate, at most one can differ and be sensitive
at both inputs. Induction, with the negations counted separately,
gives [`paid_support`](../../PNP/PureSharpPair.lean),

$$
2n+4+2w+\#\mathrm{NOT}\le |C|+1.
$$

[Alternating moves](../../PNP/PureSharpRanks.lean) in the identity
square increase the column, then advance the time. The final drop
uses a legal column just beyond the square. The rank bound requires
at least $1+\lfloor\log_2(w+1)\rfloor$ negations. Combining the
counts yields [the stated lower bound](../../PNP/PureSharpExample.lean).

## A common upper circuit

[Scan histories](../../PNP/PureSharpHistory.lean) on all-zero and
all-one words of length $2n$ have the same state and head at every
time. [Join only the cell facts](../../PNP/PureSharpJoined.lean).
All other fields come from the zero run, so the guessed word is zero.
The union allows each initial data symbol, and all the required
updates and preservations still hold. This is an example of a record
that need not be the exact run.

Comparisons and equality tests at parameter $r=w+2$ give
[one compact circuit](../../PNP/PureSharpShared.lean).
[Expansion](../../PNP/PureSharpExpand.lean) spends $2(n-r)$ more gates.
The total bound is $519(r+1)+2(n-r)$, the displayed upper bound.
The logarithmic term therefore has the correct order. No claim about
the best constant on that term is needed.

## Review

The [barrier](../../PNP/PureSharpBarrier.lean) is explicit.
The chosen lower bound minus one witnesses `PolyCone`. It meets
neither `AboveLog` nor `PowerGap` from the [residual transfer](record-costs.md).
Even picking only one input per large length of this sweep cannot
force `AboveLog`. Self-review checked the difference between the
input length $2n$ and the address field width $n+1$, the last
step of the square, the inclusion of negations, and the word
quantifier in the common upper circuit.
