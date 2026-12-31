# One explicit target for the two hardness questions

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/98e4a3aa11819ba4f34710955abd171dccd0812e/PNP) · UNIVERSAL · [Phase 11](../records/2026-12-31-universal-language.md)

For the [one-tape definitions](machine-criterion.md) write $U$ for
[`Universal.language`](../../PNP/PureUniversalCheck.lean). The verifier,
the word convention and the certificate width are all fixed. The
[main theorem](../../PNP/PureUniversal.lean) and the
[previous reduction](window-witness.md) give

$$
\begin{aligned}
\mathsf{PeqNP} &\ \longleftrightarrow\ U\in\mathrm P,\\
\neg\mathsf{PeqNP} &\ \longleftrightarrow\ U\notin\mathrm P
 \ \longleftrightarrow\ \exists F\in\mathrm{NP},\ F\notin\mathrm P\\
 &\ \longleftrightarrow\ \mathsf{Obstruction}
 \ \longleftrightarrow\ \mathsf{LinearGap},\\
U\notin\mathrm{P/poly} &\ \longleftrightarrow\
  \exists F\in\mathrm{NP},\ F\notin\mathrm{P/poly}.
\end{aligned}
$$

Here P/poly is the project predicate `Small`. The last line would
suffice for uniform separation. We have no implication in the other
direction. The first two lines do not assume choice or a rule
extracting witnesses from double negations. No hardness of $U$ has
been established.

## What the one verifier sees

Write $C(L)=6(L+1)^5$ and $H(R)=R+1+C(R)$. The input to the
[check](../../PNP/PureUniversalCheck.lean) has $L+C(L)$ bits.
Its first $L$ bits are the main word and its last $C(L)$ bits
the certificate. All addresses are evaluated on this concatenation.
The verifier uses [bounded tests](cursor-tests.md)
to quantify $L,R,n$ up to the actual length. It requires the length
equation, $2\le R\le L$, $2n\le L$, the first zero at $R$ and
the first true flag at triple index $n$ in the field starting at
$H(R)$. Those flags are at $H(R)+3i+2$. A read beyond the word
returns false. The length equation fixes $L$ by strict increase, the
first zero fixes $R$, and the flag fixes $n$. These are the
[uniqueness lemmas](../../PNP/PureEncodingLengths.lean).

Inside an intended [header](../../PNP/PureHeader.lean), $R$ ones
and a zero precede six tables, each addressed by five digits in
base $R+1$. The first five tags designate the initial state, blank,
input zero, input one, and acceptance. The last tag designates a
transition by state, scanned symbol, next state, write symbol and
direction. The $i$th original bit is at $H(R)+3i+1$.
A symmetric base $L+1$ format addresses the record. Its first
tag contains guesses. The next three mark states, head positions
and cell contents at individual times. The clauses issue no direct
certificate queries to tags four and five.

The shape test alone does not require $H(R)\le L$ or put all the
triple positions before $L$. On malformed descriptions a header
or source read, including a flag read, may therefore consult the
certificate. For the intended packed inputs $H(R)+3(n+1)\le L$
because the padding is positive. There is no overlap for those
reads in the pullback.

## Why a permissive record suffices

The [clauses](../../PNP/PureUniversalTable.lean) require the initial
head, the start state and the appropriate symbols throughout cells
$0,\ldots,L$. The initial input is the original $n$ bits followed
by the $n$ guesses. For $t<L$, an indicated head, state and scanned
symbol activate every matching transition. They force the next state,
write and any destination within the window satisfying `Moves`.
For a spurious head at $L$ moving right, or an unrecognized
direction, the head condition can be vacuous. Cells away from
the indicated head retain their facts. Left at zero stays at zero.
At $L$ each marked state must accept.

Suppose the header agrees with one actual machine on the bounded
coordinates, its states and symbols fit $R$, and the source bits agree
with $x$. The [soundness induction](../../PNP/PureTableauSound.lean)
tracks only marks of the true execution. An actual head has moved at
most $t$ cells by time $t$, so the forced successor is within range
whenever the step is required. Extra marks add requirements. They
cannot remove the true execution. Conversely, for an accepted guess
the [actual record](../../PNP/PureTableauComplete.lean) has exactly
the required behavior and the [tile](../../PNP/PureHeaderTile.lean)
places it at all queried coordinates. These facts give both directions
of [`bounded_iff`](../../PNP/PureUniversalCode.lean).

On an arbitrary malformed header, $U$ still has the literal definition
by the clauses, even if it does not describe a legal machine.
Acceptance need not certify that the header is well formed. Every
step interpreting marks as a machine computation has the required
program hypothesis. The target is in NP on **all** words.

## The two pullbacks

Given $G\in\mathrm{NP}$, first use
[`Transfer.transfer`](../../PNP/PurePadClosure.lean) to get an
increasing family $F$ of certificate width $n$. Both P membership
and small circuits for $F$ transfer to $G$. Write $M,T$ for the
fixed verifier and polynomial clock of $F$. For sufficiently large
fixed $R$, take $d$ to be the description of $M$, $m=T(2n)+1$ and

$$
 u = \mathrm{headerWord}(R,d)\,\Vert\,\mathrm{encode}(x,m),
 \qquad L=H(R)+3(n+m).
$$

Positive padding supplies the first gap even for $n=0$. The
[pointwise identity](../../PNP/PureUniversalCode.lean) $F(x)
\leftrightarrow U(u)$ holds since $L$ covers the full clock and
halting states are absorbing. Prefix insertion, triple conversion
and polynomial padding give [the uniform implication](../../PNP/PureEncodingLengths.lean).
For a circuit bound $S$ on $U$, the corresponding
[bound on $F$](../../PNP/PurePack.lean) is $S(L)+n$.
The circuit proof makes no assumption that a machine lists the
circuits efficiently.

`Complete` packages NP membership with these two implications for
every source family. This local name makes no additional claim about
any other definition of completeness. Applying the first implication
to a putative hard language proves that $U$ is hard, and hardness of
$U$ supplies the existential witness directly. Also $U\in\mathrm P$
implies `PeqNP` by the first implication and $\mathrm P\subseteq\mathrm{NP}$.
Taking the contrapositive gives the displayed constructive result.

## Quantifiers at a fixed width

[`Universal.simultaneous`](../../PNP/PureUniversalThreshold.lean)
gives a threshold $c$. For **every** $e\ge c$ and each of
$q(n)=C(n)$ and $q(n)=n$,

$$
\neg\mathsf{PeqNP}\quad\longleftrightarrow\quad
\neg\exists d\ \forall b,\ \mathrm{failsAt}(\mathrm{budget}(e),q,
                         \mathrm{budget}(d),b)=0 .
$$

At the first width use $U$ itself. At the second width use an
increasing complete image with both comparison matrices. One
budget covers the corresponding verifier for all windows. A
common passing decider budget would then cover this complete
language on each window, contradicting [negative hardness](finite-choice.md).
Conversely, `PeqNP` supplies a common budget by the phase 10
argument. The threshold is given existentially. This argument
leaves both sides of the equivalence open. See the
[single-language tests](single-language-tests.md) for a version
without an outer search over verifier descriptions.
