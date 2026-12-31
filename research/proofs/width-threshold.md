# A threshold for every polynomial certificate length

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/888cb099f40be307833f8e9d33646212c75611c4/PNP) · WIDTH · [Phase 12](../records/2026-12-31-certificate-width.md)

Use $W_q(F)$ for [`AtWidth F q`](../../PNP/PureWindowFixed.lean), defined by

$$
\exists V\in\mathrm P\quad \forall n,x\quad
F_n(x)\ \longleftrightarrow\
\exists y\in\{0,1\}^{q(n)},\ V_{n+q(n)}(xy).
$$

The verifier sees the concatenation with no delimiter. Width
is exact. The polynomial convention here is the closure of
natural constants and the variable under addition and
multiplication. The classification below uses this syntax.
For example, it makes no claim about logarithmic widths.

## Bounded widths

[`Constant.at_plus`](../../PNP/PureConstant.lean) gives
$W_{q+c}(F)\leftrightarrow W_q(F)$ for every function $q$
and fixed natural $c$. To remove one bit, test the two fixed
extensions and take their union. The [first pass](../../PNP/PureConstantFirst.lean)
on a [machine with protected input](../../PNP/PureConstantMachine.lean)
and the [union proof](../../PNP/PureConstantUnion.lean) account
for the one-tape running time. To add one bit, discard the
last bit before applying the original verifier. For each
constant $c$, $W_c(F)\leftrightarrow F\in\mathrm P$.

A stronger [finite-window statement](../../PNP/PureWidthFlat.lean)
holds. Fix a verifier frame and an upper bound on the constants.
One decider budget passes on every window for every width in
that finite range. For one width, clock the finite roster entries.
Their full languages admit P machines by the hypothesis that
all such width projections are easy. A finite upper bound on
those machines handles all windows. Repeat over the finitely
many widths. The [clock example](time-diagonal.md) rules out
dropping the upper bound in general.

## Unbounded polynomial widths

The [profile lemma](../../PNP/PureWidthProfile.lean) proves by
induction on the syntax that a polynomial $q$ is either constant
or satisfies $n\le q(n)$ for every $n$. In a product, a zero
constant factor absorbs the unbounded factor. The case $n=0$
needs only nonnegativity. Consequently, the second case is
equivalent to unboundedness for this class of polynomials.

For the second case there is [one P verifier](../../PNP/PureWide.lean)
whose width-$q$ projection is complete in the
[project sense](universal-language.md). Start with a word $x$
of length $L$. Encode it in triples with $C(L)+1$ padding
triples, where $C(L)=6(L+1)^5$. The encoded length is

$$
s(L)=3(L+C(L)+1).
$$

A [virtual word](../../PNP/PureWideData.lean) takes its first
$L$ bits from positions $3i+1$ and its next $C(L)$ bits
from positions $s(L)+j$ of the combined input. The first
gap at $3L+2$ determines the split on encoded inputs. The
[embedding](../../PNP/PureWideEmbedding.lean) only needs
$q(s(L))\ge C(L)$ for each $L$. A passing certificate yields
enough bits and any requested valid certificate can be extended
to the given length. The [read operation](../../PNP/PureWideRead.lean),
[ports](../../PNP/PureWidePorts.lean) and
[run checks](../../PNP/PureWideTableau.lean) respect the length
of the virtual word even on malformed data. This verifier may
define different answers outside the image for different $q$.
A [second construction](pruned-languages.md) also fixes these
answers.

## The quantifiers on failure

Let $\mathrm{Fail}(e,q)$ abbreviate the absence of a single
decider budget $d$ passing every finite window against verifier
budget $e$ and width $q$. The [classification](../../PNP/PureWidthDichotomy.lean)
proves

$$
\exists c\ \forall e\ge c\ \forall q\in\mathrm{Poly},\qquad
\mathrm{Fail}(e,q)\ \longleftrightarrow\
  \bigl((\forall n,\ n\le q(n))\land\neg\mathsf{PeqNP}\bigr).
$$

The same $c$ bounds the verifier across all lengths and all
polynomial widths. Its clock applies to the **combined** input.
For each polynomial $q$ this gives three equivalent conditions.

1. Some $e$ has $\mathrm{Fail}(e,q)$.
2. Some $F$ satisfies $W_q(F)$ and $F\notin\mathrm P$.
3. $q$ is nonconstant and $\neg\mathsf{PeqNP}$ holds.

For the circuit version the last two statements correspond after
replacing the P lower bound by failure of `Small` and replacing
$\neg\mathsf{PeqNP}$ by the existence of some NP language
without polynomial-size circuits. Constant projections have
small circuits by [machine simulation](../../PNP/PureTime.lean).
This transfer does not convert a general P lower bound into a
circuit lower bound.
