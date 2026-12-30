# A constructive general-circuit exclusion criterion

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · BANDS_02 · COSTED_BANDS, FAMILY_BOUND

**Result.** Let $F_n$ be monotone predicates on $n$ input bits. Fix a
nonnegative integer $d$. Suppose that for every exponent $A$ and every
starting length $m$ some $n\ge m$ admits a sequence of comparisons
against all size-$n^A$ monotone circuits with less than one unit of
directed loss and $k(d+1)>n$ marked drops. Then for every polynomial
bound, ordinary circuits of that size fail at arbitrarily large lengths.
The predicate family is fixed throughout. The existence of such a family
in NP is an open premise.

The kernel statement is
[`PNP.Pure.no_polynomial_family`](../../PNP/PureFamily.lean).
It is the sufficient direction of the [interval criterion](intervals.md)
with a new direct cost recurrence. It uses neither the external monotone
lower bound nor the computer enumeration.

## Exact representation

The [shared program syntax](../../PNP/Transcript.lean) introduces named
wires by extending the wire type with a fresh point. Each step is a free
constant, a binary AND/OR gate, or a unary NOT. Any previous wire can be
named any number of times. The [constructive interpretation](../../PNP/PureCircuit.lean)
uses Boolean wires and a predicate `Test` for monotone computations.
Its composition rules add the two costs and one gate for AND or OR.
Binding introduces the result once and charges it once. Descriptions of
outputs can be replaced under pointwise logical equivalence. No equality
between functions or propositions is required for this change.

A batch is a finite list of words, allowing repetitions. A comparison from
$U$ to $V$ with error $e$ requires
$\#_U(g)\le\#_V(g)+e$
for each size-bounded Boolean test $g$, counting the words where $g=1$.
A marked step requires that $F$ hold on every source word and fail on
every destination word. [`Trace`](../../PNP/PurePath.lean) stores these
conditions, the sum of the integer errors and the number of marks. The
formal inequality requires only that the loss be less than the initial
list length. Equal-length batches are a special case representing
rational probability distributions. The unnormalized inequalities
are used literally if list lengths differ. The real-weight version in
the earlier note has a separate proof.

## Cost derivation

Write $n$ for the number of raw inputs, $s$ for a general circuit budget,
and $m$ for the cost of an individual available monotone subcircuit.
The following recurrences are definitions in the linked Lean files.

| Cost | Exact budget | Reason |
|---|---|---|
| $C(n,m)$ | $2(n+1)n+mn$ | [A threshold on a list of signals](../../PNP/PureCounting.lean) |
| $T(n)$ | $C(n,0)$ | A threshold on raw wires |
| $L(n,s)$ | $2s+T(n)n$ | [One exact layer](../../PNP/PureLayer.lean) |
| $B_0$ | $T(n)+(T(n)+L(n,s)+1)+1$ | Clamp a layer by two thresholds |
| $B_{d+1}$ | $B_d+(B_d+C(n,B_d)+1)+1$ | [Glue two overlapping intervals](../../PNP/PureSeparation.lean) |
| $S(n,s,d)$ | $T(n)+B_d$ | Budget covering upper cuts and interval separators |

**Counting.** Bind each of $n$ signals once. For each prefix retain one
row of $n+1$ Boolean thresholds. The zero threshold is constant.
For $j+1$ take the previous threshold $j+1$ OR the conjunction of the
current signal and the previous threshold $j$. A row costs at most
$2(n+1)$ gates. [`Real.list` and `Real.bind`](../../PNP/PureSharing.lean)
charge a signal once even if many later gates refer to it. Thresholds
above $n$ are constant zero.

**Layer simulation.** On weight $a$, clearing bit $i$ and testing at
least $a$ ones gives its complement. The wire list is duplicate-free
and complete, so the count falls by exactly the cleared bit. Bind these
$n$ complements. With both signs now available, an AND/OR gate needs
at most two monotone gates and a NOT exchanges the roles for free.
[`simulate_on`](../../PNP/PureRails.lean) requires correctness on the
given family of valuations only. This is why the construction works
even when the layer circuit has arbitrary off-layer values.

**Interval induction.** A separator for $[a,b]$ accepts all positives of
weight at least $a$ and rejects all negatives of weight at most $b$.
Given separators $G,H$ for $[a,b]$ and $[a+1,b+1]$, put
$$
 U(x)=\left[\sum_i G(x^{-i})\ge n-a\right],\qquad
 J(x)=G(x)\land(H(x)\lor U(x)).
$$
For positives of weight at least $a+1$, both $G$ and $H$ accept. For
weight $a$, clearing any zero leaves a positive input of that weight,
so $U$ accepts. Negatives of weight at most $b$ fail $G$. At weight
$b+1$ a negative input fails $H$, and clearing any of its $b+1$ ones
leaves a negative input at weight $b$ by monotonicity. At most
$n-b-1<n-a$ terms can accept, so $U$ fails as well. This proves the
induction including the span-one step. The formal proof chooses a
natural threshold $t$ with $a+t=n$, avoiding any convention about
truncated subtraction.

**Final comparison.** [`short_bands`](../../PNP/PureBands.lean) now
applies with the weight statistic, yielding $k(d+1)\le n$ whenever a
size-$s$ ordinary program computes the predicate and the comparison
budget is at least $S(n,s,d)$. For each fixed $d$, composition with
a polynomial size bound $s=s(n)$ is polynomial. The formal proof closes
natural-coefficient polynomials under addition and multiplication,
and proves each is eventually bounded by $n^A$ for some $A$.
It weakens a trace at the larger budget to the smaller one, giving the
contradiction at arbitrarily large lengths. This excludes all polynomial
circuit families, with no bound on the number of NOT gates.

## Logical scope

The fixed span $d$ is chosen before the exponent. One cannot take a
different span growing with the requested test size in the last argument.
A language-specific proof still needs monotonicity, NP membership and
the full path premise. The proof provides no path generating construction
for a hard NP language. The [first-phase equivalence](intervals.md)
explains why this missing premise remains difficult.
