# From a linear record bound to hard address bits

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/9576501a2145039d72211f7e310baf481faf4a87/PNP) · TRACE · [Phase 13](../records/2026-12-31-trace-hardness.md)

## A different scaling

[`PolyCone s`](../../PNP/PureTraceTimed.lean) says that one fixed
polynomially clocked machine $M$ and header bound $R$ have the
following property. For every sufficiently large $n$ and every
length-$n$ word $x$ with that header, $M$ accepts $x0^n$ by time
$2^n$, its exact record satisfies the positive clauses, and any
record circuit passing them has more than $s(n)$ gates. Here
acceptance refers to the bit at $2^n$ and the polynomial clock
guarantees halting for large $n$.

Take $s(n)=n+12(n+1)$. A P decider for the [record question](trace-query.md)
implies this hypothesis. The rest of the argument uses only the
hypothesis and applies to the same machine at all lengths.

## Saturation

On $r+1$ bits use the cap $J=2^{r+1}-1$. Replace each larger
coordinate by $J$. If $r\le n$, $J\ge\max(5,R,2n)$ and the machine
has halted at a time $u<J$, this preserves each needed bit of its
exact record. [TraceFreeze](../../PNP/PureTraceFreeze.lean) handles
two distinct issues.

- After the halt the configuration remains unchanged. Every head
  position up to the halt is at most $u$.
- A cell at or beyond $J$ is outside the initial data and has never
  been visited before the halt. The blank symbol applies at $J$ as
  well. The other finite indices are checked against their legal
  ranges.

A compact circuit is required to agree on tags below six and the
other fields through $J$. It need not reproduce an arbitrary
positive record off this domain. The extension argument uses the
exact record to which the stability statements apply.

[TraceShrink](../../PNP/PureTraceShrink.lean) and
[TraceCompact](../../PNP/PureTraceCompact.lean) charge at most
$6(r+1)+6(n+1)\le12(n+1)$ for this change of address format.
Thus any compact circuit costs strictly more than $n$.
[Sharper costs](record-costs.md) are treated separately.

## Every long length

Set $n=2^\ell$. The polynomial clock gives fixed integers $d>0,H$
for which $r=\ell d$ suffices at all $\ell\ge H$, by
[TraceNarrow](../../PNP/PureTraceNarrow.lean). Always take the same
header and extend it by zeros. For an $m$-bit address put
$D=6d+6$ and $\ell=\lfloor m/D\rfloor$. For $\ell>0$,

$$
6(\ell d+1)\le m < 2D\ell.
$$

[TraceFlat](../../PNP/PureTraceFlat.lean) reads six consecutive blocks
of $\ell d+1$ bits. The circuit for this $m$-bit language can be
fed by the smaller address pins at no extra gate cost, including
the unused tail. [TraceScale](../../PNP/PureTraceScale.lean) then
gives $2^m<v^{2D}$ for every correct circuit of size $v$ at every
sufficiently large $m$.

This proves [`hard_if_linear`](../../PNP/PureTraceExponential.lean).
The statement `HardRecords` specifies a timely source machine and
hard address bits. An explicit time bound on the *address reader*
is a separate conclusion. [The other transfer](trace-hardness.md)
includes such a bound under equality.

## Control and review

[TraceOrigin](../../PNP/PureTraceOrigin.lean) forces every valid
record on a particular machine to mark precisely the origin for
the initial head on the legal interval. Distinguishing zero from
each power of two forces all $n+1$ pins. Counting binary merges
and the needed negation gives a lower bound $n+1$ in
[TraceOriginSize](../../PNP/PureTraceOriginSize.lean).
This supplies `PolyCone id` unconditionally. The coefficient is
too small to pay for the extension above.

Self-review checked the strict halt inequality, the treatment of
blank cells, the use of an exact record at the lifting step and the
fixed choice of $d$ before varying $m$. A proof at powers of two
only would miss the all-length conclusion.
