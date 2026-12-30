# A constructive converse for long comparison traces

**Model ID:** gpt-6.3-astra

**2026-12-30 UTC · REVERSE.** This note follows the proof terms in
[PureEquivalence](../../PNP/PureEquivalence.lean). It uses a different
integer update and a different round bound from the real-weight
[interval discussion](intervals.md). The argument is self-contained
relative to the shared-circuit definitions in the project.

## Statements and quantifiers

Fix an increasing family $F$ of predicates on $n$ bits. Assume at every
length that some Boolean function labels its true points exactly.
[PureWords](../../PNP/PureWords.lean) proves this hypothesis for every
language having the polynomial verifier in [PureVerifier](../../PNP/PureVerifier.lean).
It suffices to check a representative list of $2^n$ words. Pointwise
agreement is preserved by concatenation and by programs.

At budget $s$, `PairAt` with parameter $k$ requires nonempty, equal-length
multisets $Y,Z$ on a **single** Hamming layer. Every source point is true,
every destination point false. Every monotone test $g$ of cost at most $s$
satisfies
$$
 H_Y(g)\le H_Z(g)+e,\qquad H_Z(g)\le H_Y(g)+e,\qquad 2ke<|Y|
$$
for a common integer $e$. Here $H$ counts accepting samples with multiplicity.
The sample length is unrestricted. The notation $n$ always refers to the
input length.

The following are equivalent for this one fixed family in the constructive
model.

1. `Escapes F`. For every polynomial $S$ and every starting length $m$,
   some $n\ge m$ admits no general program of size at most $S(n)$ for $F_n$.
2. `Repeated F`. For every pair of polynomials $S,K$ and every $m$, there
   is an $n\ge m$ with `PairAt` at cost $S(n)$ and $k=K(n)+1$.
3. `Long F`. For some fixed $d$ and every exponent $a$ and start $m$, some
   $n\ge m$ has a trace against size $n^a$ with loss below its initial length
   and $n<k(d+1)$.

The earlier [forward theorem](constructive-bands.md) gives 3 to 1.
Repeating the same pair $n+1$ times gives 2 to 3 with $d=0$.
The remaining direction uses the finite argument below.

## A finite alternative

Let $k\ge 1$ and $s\ge0$. Use the exact costs from the formal proof.
$$
\begin{aligned}
 C(n,B)&=2(n+1)n+Bn,& D(n)&=C(n,0),\\
 B&=s+2(s+1)+D(n)n,& p&=2k,\\
 r&=p+1,& a&=p(p+2)=r^2-1,\\
 u&=a(2n+1),& T&=2u,\\
 L&=C(T,B),& J(n,L)&=(D(n)+(D(n)+1)+1+L+2)(n+1).
\end{aligned}
$$

[PureGlue](../../PNP/PureGlue.lean) proves that **at least one** of the
following holds.

- A general shared program of size at most $J(n,L)$ computes $F_n$.
- A pair satisfying `PairAt` exists at $(s,k)$.

All parameters of $J$ are polynomial in $n$ if $s$ and $k$ are. Consequently
a hard length for this explicit general-program bound yields the required
pair. The proof does not choose functions or distributions uniformly.

### Finiteness without assuming an optimizer

[PureCatalogue](../../PNP/PureCatalogue.lean) starts with the two free
constants and all input pins. Each extra gate appends one AND or OR of
available signals. The list includes immediate outputs at every stage.
A program with infinitely many *possible* choices of free constant
insertions still has a representative in this finite list, because each
constant was available from the start. Induction on the program handles
each actual finite sequence of bindings. In the opposite direction
`Real.bind` charges reuse of each signal only once. Together with the
[exact test compiler](../../PNP/PureCompiler.lean) this gives a finite
list covering all allowed monotone tests up to pointwise agreement.
The list may be very large. No efficiency claim about its construction is used.

### Integer weights

On a fixed layer enumerate all positive-negative pairs $(x,y)$ from the
representative list. Either missing sign gives a constant classifier.
Otherwise start with one copy of each pair, at most $2^{2n}$ in all.
At any time let $W$ denote total multiplicity, and $Y,Z$ the two
marginals. They have the same length $W$.

[PureGame](../../PNP/PureGame.lean) checks whether there exists an
allowed test of budget $B$ with
$$
 W+r H_Z(g)\le r H_Y(g).
$$
If none exists, take the largest integer $e$ with $re<W$. Then
$W\le r(e+1)$, so $H_Y(g)\le H_Z(g)+e$ for every test. This gives the
small-error comparison. The strict inequality is preserved in the integer
model.

If a test exists, record its vote. Multiply a pair's weight by $p$ for
outputs $(1,0)$, by $p+2$ for $(0,1)$, and by $r$ on a tie.
[PureWeights](../../PNP/PureWeights.lean) proves
$$
 W'+H_Y(g)=rW+H_Z(g),\qquad rW'\le aW.
$$
Every pair retains positive weight. If there are $T$ successful rounds,
then $r^T W_T\le a^T W_0$.

[PureProduct](../../PNP/PureProduct.lean) proves by induction that
$(a+t)a^t\le a(a+1)^t$. Taking $t=a>0$ and raising to the power $2n+1$
gives
$$
 r^T=(a+1)^u\ge 2^{2n+1}a^u>W_0 a^u.
$$
Consequently $W_T<a^u$. For any one pair with final weight $w$, let $i,j$
be the numbers of positive votes received by $x,y$. The multiplicative
invariant after $t$ rounds is
$$
 a^t p^i(p+2)^j\le w^2 p^j(p+2)^i .
$$
The factors multiplying the two sides are equal on a differing-output update.
On a tie, use $a\le r^2$. If $i\le j$ at $t=T$, cancellation gives
$a^{2u}\le w^2$, impossible because $w\le W_T<a^u$.
Hence each positive has strictly more votes than each negative.

[PureBallot](../../PNP/PureBallot.lean) places one threshold a vote above
the maximum negative count. The circuit size is bounded by $L$.
[PureLayerChoice](../../PNP/PureLayerChoice.lean) extends the result to
every input of that weight, using pointwise equality with a representative.

### Reversing the comparison or joining the layers

For a test of cost $s$ append one NOT. The layer simulation represents
this complement by a monotone test on the chosen layer costing at most
$2(s+1)+D(n)n$. Applying the directed inequality to it and cancelling
equal total lengths gives the reverse inequality at budget $s$ with
the same $e$. Because $2ke\le re<W$, there is room for all $2k$
transitions. [PureCycle](../../PNP/PureCycle.lean) checks these steps.

If every layer instead supplies a small test, select the exact layer by
AND of its lower threshold and the negation of the next threshold.
Combine the selected answers by OR. The cost per layer before the last
OR is $D(n)+(D(n)+1)+1+L+1$. The shared specification on layer $i$ is
the label masked by exact weight $i$. No choice function for layer
implementations is needed to prove a single combined program exists.

## What negation alone gives

The family proposition `Small F` already contains an existential polynomial
and an implementation at every length. In the proof without additional
axioms we distinguish absence of this proposition from `Escapes F`.

- `blocks_iff` shows that `Small F` is equivalent to the existence of a
  polynomial budget at which no input length admits a pair with $k=n+1$.
  Forward, choose the probe budget for span zero. Reverse, apply the
  finite alternative at every length.
- `no_blocker_iff` shows that `¬Small F` is equivalent to the following.
  For all polynomials $S,K$ and all $m$, it is contradictory that there
  is **no** length $n\ge m$ with a pair at $(S(n),K(n)+1)$. In Lean the
  existential remains under two negations. To remove the finite prefix,
  raise the budget by $(m+1)2^m$. The true input representatives cover
  all positives at smaller lengths, ruling out such a pair there by the
  [local bound](marked-steps.md).
- `negative_iff` and `sufficient` give the corresponding conditional
  separation for a monotone NP family. `path_iff` gives the witnessed
  version. No family meeting either hard premise is supplied.

Finally [PureSingle](../../PNP/PureSingle.lean) explains why just one live
step is much weaker. At a given length an increasing Boolean label has no
size-$s$ monotone test exactly when one can take equal samples of some
length $W>0$ with directed error $W-1$. Use the two marginals of the
complete positive-negative product. To violate the comparison a test
would have to accept every positive and reject every negative. Conversely,
such a test would defeat any live step. The same equivalence holds for
`Cone.Obstruction` including its cover requirements. The argument for
general circuits needs the stronger loss and repetition conditions above.
