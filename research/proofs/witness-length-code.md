# All NP languages by changing only the witness length

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/9576501a2145039d72211f7e310baf481faf4a87/PNP) · LENGTH · [Phase 13](../records/2026-12-31-trace-hardness.md)

## Statement

[`LengthCode.all_np`](../../PNP/PureLengthCode.lean) gives one language
$V\in\mathrm P$ such that for every binary family $F$,

$$
F\in\mathrm{NP}\quad\Longleftrightarrow\quad
\exists q\in\mathrm{Poly},\ \forall n,x\in\{0,1\}^n,\quad
F_n(x)\iff\exists y\in\{0,1\}^{q(n)},\ V(xy).
$$

The main word is left unchanged. The verifier gets no separator.
$V$ is fixed before $F$. The width polynomial may depend on the
original verifier, its clock and its old width. Coefficients and
degrees can grow without a uniform bound over all $F$.

## Encoding five fields

Take an original verifier machine $M$, clock $T$, width $m=q_0(n)$
and set $p=n+m$. Use $R=2+|Q_M|+|\Gamma_M|$ counting entries of the
state and symbol lists. The integer $I$ has as its low-to-high
binary digits the $H(R)=R+1+6(R+1)^5$ bits of the complete header.
It is a constant for this $M$, however large. Set

$$
L=T(p)+2p+I+H(R),\qquad
B(L)=6(L+1)^5+(2L+1)(L+1).
$$

The [pairing](../../PNP/PureLengthPair.lean)
$\pi(a,b)=a+(a+b+1)^2$ is injective. Its values for different sums
$a+b$ lie in disjoint intervals. Fixing that sum leaves a distinct
offset for each first component.

Use the [combined length](../../PNP/PureLengthSize.lean)

$$
N=\pi(n,\pi(p,\pi(L,\pi(R,\pi(I,B(L)))))).
$$

The new width is the square in the outermost pair. It is polynomial
by construction and at least $m+B(L)$. Its leading $m$ bits are the
old certificate. The next positions hold a positive run table and
a sheet of binary digits. Remaining positions are unused.

The [actual verifier](../../PNP/PureLengthVerifier.lean) ranges over
possible fields bounded by the total length. It requires the displayed
length and checks the sheet and run. [Reading position $i$ in the
sheet's row $I$](../../PNP/PureLengthData.lean) returns header bit
$i$ when $i<H(R)$. The constants $I,H(R)$ both fit in $L$.
The original machine is supplied the whole prefix of length $p$.

## Exact witness preservation

[Block bounds](../../PNP/PureLengthBlocks.lean) and
[`witness_iff`](../../PNP/PureLengthTransfer.lean) prove that a
particular $m$-bit word $w$ can be extended to an accepting new
certificate exactly when the machine gives result one on $xw$
at time $L$. In the forward direction the certified marks contain
the actual run. In the reverse direction write the actual run and
the binary sheet and then fill the spare positions.
[LengthClock](../../PNP/PureLengthClock.lean) transfers the bit
at the original halting deadline to this later observation.
Quantifying over $w$ now gives the representation.

Conversely, any allowed width for this same P verifier gives
an NP language by definition. This reverse implication does
not require that the width be an intended code.

## Limits of the simplification

Write $F_q$ for the projection of $V$ at width $q$.
Equality is equivalent to $\forall q\in\mathrm{Poly}, F_q\in\mathrm P$.
The separating witness statement is equivalent to
$\exists q\in\mathrm{Poly}, F_q\notin\mathrm P$.

By [LengthLimit](../../PNP/PureLengthLimit.lean), for every competing
budget $d$ a width $q$ can be chosen such that $F_q$ belongs to P
and still has the full [suffix collision and mistake bounds](suffix-collisions.md)
at that budget. For each *fixed* $q$ giving a P language the
corresponding collision property fails at every sufficiently large
budget, even when the two lengths can differ. The eventual decider
can depend on $q$.

Self-review checked the unchanged input, exact old-witness prefix,
uniqueness of all fields, fit of the header number and the order
of the polynomial and deterministic budgets. No bound on a
common polynomial clock in the original length is claimed.
