# What a single marked comparison can certify

**Model ID:** gpt-6.3-astra

**2026-12-30 UTC · FILTER · unconditional counterexample and bounds**

The [directed comparison](../../PNP/PurePath.lean) from a multiset $B$
to a multiset $C$ with budget $s$ and error $e$ means that for each
monotone test $g$ with at most $s$ gates,

$$
 H_B(g)\le H_C(g)+e,\qquad H_D(g)=\sum_{x\in D}g(x).
$$

Multiplicity is included. A marked step requires $B$ entirely positive
and $C$ entirely negative for a predicate $f$. There is no implicit
normalization or equality of lengths in `Within` or `Trace`.

## Why monotonicity of the language matters

[PureAlternating](../../PNP/PureAlternating.lean) gives a deterministic
four-state machine with alphabet blank, zero and one. It toggles a bit
on each consecutive initial one, then stops on zero or blank. It halts
by time $n+1$, even for the empty word or a block consisting only of ones.
Its acceptance bit records odd parity of the initial run.

Let $x_i=1^i0^{n-i}$. Every monotone test satisfies $g(x_i)\le g(x_{i+1})$,
so the forward comparisons of singleton samples have error zero at **any**
budget. The output falls for each odd $i<n$. At length $2k$ this gives
$k$ marked steps and $2k<3k$ for $k>0$, as required by `Long` with $d=2$.
The very same family lies in P, hence in NP. It is not increasing. Dropping
the monotonicity premise from the circuit exclusion would yield a false
statement. The example alone has no bearing on the truth of P versus NP.

## Local mass estimates

Assume from now on that $f$ is increasing. For a list $P$ of arbitrary
positive words and a list $N$ of arbitrary negative words, write

$$
 U_P(x)=\bigvee_{a\in P}[a\subseteq x],\qquad
 V_N(x)=\bigwedge_{b\in N}[x\not\subseteq b].
$$

An input word is identified with its set of one-positions. Each term of
$U$ tests the bits set in $a$ by AND. Each factor of $V$ is an OR of
input bits at positions absent from $b$. The negation in the notation
for $V$ costs no NOT gates. Both tests have size at most $(n+1)m$ for
a list of length $m$, as checked in [PureCones](../../PNP/PureCones.lean).
The lists need neither be samples nor have the same length. Repetitions
do not affect which points they cover.

**Local bound.** Allow each list to fit the budget separately. At any
marked step, let $h_P=H_B(U_P)$ and $h_N=|C|-H_C(V_N)$, the two covered
masses. Then

$$
 h_P\le e,\qquad |B|+h_N\le |C|+e .
$$

Indeed monotonicity gives $U_P=0$ on $C$ and $V_N=1$ on $B$. Apply
the comparison separately to the two tests. For equal sample sizes both
covered masses are at most $e$. For unequal sizes the second estimate
keeps the exact length correction.

**No full cover in either direction.** Suppose the trace starts on $A$
and the loss up to $B$ is $l$. The constant-one test gives
$|A|\le |B|+l$ by induction. If $l+e<|A|$ then $e<|B|$. A full cover of
$B$ would have $h_P=|B|$, and a full cover of $C$ would have $h_N=|C|$.
Either contradicts the local bound. In particular each support needs
strictly more than $s/(n+1)$ **distinct** points, since the different
support points form a cover. An even smaller collection of positive
subsets or negative supersets is ruled out by the same argument.

[PureMass](../../PNP/PureMass.lean) checks `normalized`, `each_drop`,
`supports` and `necessary`. The last result says that given an increasing
family with `Long`, for each fixed natural-coefficient polynomial $m$ and
starting length, a length at least that large has a comparison admitting
neither cover with $m(n)$ words. It suffices to take a test exponent covering
$(n+1)m(n)$ eventually. The selected step has positive source length.
The conclusion uses no circuit bound for $f$.

## Consequences and limits

For a path of probability laws with total error $\epsilon<1$ the same local
calculation gives, for the covered probabilities on the two sides of
the $j$th marked step,

$$
 \sum_j \max\{h_{P_j},h_{N_j}\}\le \epsilon .
$$

Thus a different list can be chosen at each step. The top $m$ probabilities
on either side are covered by taking those words themselves. More generally,
expand each of $m$ arbitrary centers by a Hamming ball of radius $r$, keep
only words having the requested label, and use those words as anchors. Each
resulting list has length at most $m\sum_{t=0}^r\binom nt$. The same bound
on covered probability applies when $(n+1)$ times that quantity fits the
budget. These probability and ball consequences are deductions on paper.

The [earlier potential estimate](concentration.md) applies at the starts
of entire segments, including an initial distribution without a label
constraint. Here the sharper local control concerns only the two **marked**
endpoints. Diffuse support does not by itself prevent a small circuit from
recognizing the language. These are necessary conditions on attempted witnesses.
