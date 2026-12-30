# Ordered comparisons for monotone block composition

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · PIVOT · CUT, SPLIT, WALK · deterministic separation criteria

## Question and model

How many NOT gates are forced when an outer monotone Boolean function $F$
combines disjoint blocks $h_i$? A block may be very hard for monotone
circuits even if ordinary circuits compute it efficiently. No particular
complexity assumption about NP is made in this note.

A circuit is an acyclic network with binary AND/OR, unary NOT, arbitrary
sharing, free constants and one output. Size $S$ counts **all** gates,
including the $q$ NOT gates. Set $Q=2^q$. The monotone test class
$\mathcal M_S$ uses at most $S$ AND/OR gates. Substitution of constants
cannot increase this cost. Write $L_+(h)$ for minimum monotone size.

Throughout, $F$ is monotone on $b$ bits. Each $h_i$ is a nonconstant
monotone Boolean function on its own nonempty input block, hence it has
values 0 and 1 at its endpoints. The composed function is
$G(x)=F(h_1(x_1),\ldots,h_b(x_b))$.

## 1. One monotone test per threshold

**Lemma C.** For a circuit $C$, record the input bits of the NOT gates
in topological order, first bit most significant. Let their integer value
be $r(x)$, and append the actual output bit to obtain $z(x)=2r(x)+C(x)$.
Then $0\le z<2Q$, and for every integer threshold $t\ge0$,
$[z>t]\in\mathcal M_S$. In particular both $[r\ge j]$ and
$[r>j]\lor([r=j]\land C)$ are in $\mathcal M_S$ for each $j\ge0$.

The comparison argument follows the rank cuts in
[Nunley, Section 11](https://hexagonmath.org/pdf/2612.04373v1#page=18).
It also appears in related form in the [source notes](../sources.md).

**Proof.** Process the circuit as a list of new wires. At a binary gate,
compute its value once and keep it for the remaining list. At a NOT gate
let $a$ be its input, and let $D=2^{q'}\,2$ where $q'$ is the number of
later NOT gates. The residual code lies between $0$ and $D-1$.
For $t<D$ take $a$ OR the residual comparison at $t$ with this NOT output
frozen to 1. This is correct because $a=1$ already exceeds the threshold,
and if $a=0$ the frozen output is exact. For $t\ge D$ take $a$ AND the
residual comparison at $t-D$ with this NOT output frozen to 0. At the
output wire use that wire for threshold 0, and constant zero otherwise.
Each processed NOT gate costs one binary gate, with only one continuation.
No shared prefix is duplicated. The rank tests use thresholds $2j-1$
(for $j=0$ use constant one) and $2j$, respectively. Thus $r$ is
nondecreasing. This proof does not claim that all thresholds together
cost $S$ gates.

[Lean](../../PNP/Transcript.lean) proves `Program.code_bound`,
`Program.output_parity`, `Program.cut` and `Mono.increasing`. Its `Program`
represents a topologically ordered circuit. `Mono.bind` reuses an intermediate
signal, charging the two subprogram costs once. A circuit DAG can be listed
in topological order by naming each new output wire. This representation
explanation is external to the Lean theorem.

## 2. Pivotal restrictions, with no distribution hypothesis

Identify Boolean vectors with sets. A pivot of $F$ is $(A,i)$ with
$i\notin A$, $F(A)=0$ and $F(A\cup\{i\})=1$. Write
$B=[b]\setminus(A\cup\{i\})$. Define
$$
F_L(T)=F(T\cup\{i\})\quad (T\subseteq A),\qquad
F_R(U)=F(A\cup U)\quad (U\subseteq B).
$$
Set $p(F)=0$ for a constant. Otherwise define
$$
p(F)=\max_{(A,i)}\bigl(1+p(F_L)+p(F_R)\bigr).
$$
Every nonconstant monotone Boolean function has a pivot by following
an increasing chain from empty to full. The recurrence always reduces arity.

**Theorem P.** If $C$ computes $G$ exactly and every block satisfies
$L_+(h_i)>S$, then $p(F)<Q$.

**Proof.** More generally, if the transcript ranks on the current
restriction are all in $[l,u]$, show $p(F)\le u-l$. This is immediate for
a constant. At a pivot set other block inputs to their top endpoints on
$A$ and bottom endpoints on $B$. Only block $i$ is free. On this slice
$C=h_i$. Take the minimum rank $a$ attained on a positive input and the
maximum rank $c$ attained on a negative input. If $a\ge c$, the cut
$[z>2a]$ equals $h_i$ on this slice. This contradicts monotone hardness by
Lemma C. Hence $a<c$.

Fix the attaining positive block for the left subproblem and keep $B$ at
bottom. All ranks are at most $a$ by monotonicity. Fix the attaining
negative block for the right subproblem and keep $A$ at top. All ranks
are at least $c$. Induction gives $p(F_L)\le a-l$ and $p(F_R)\le u-c$.
Adding one gives at most $u-l$. Take the maximum and then the initial
interval $[0,Q-1]$.

For a nonconstant threshold $[|x|\ge t]$, choose $|A|=t-1$.
The two subfunctions are AND on $A$ and OR on $B$. Each has score equal
to its arity by the same recurrence, including the empty cases.
Thus the threshold has score $b$ and forces $2^q>b$. This includes
thresholds other than OR. For plain OR,
[Cruz, TR26-361](https://eccc.weizmann.ac.il/report/2026/361/) states a
slightly sharper binary-gate accounting. No priority claim is made here.

## 3. A different condition using distributions

For distributions $P,R$ on the same cube, say the directed error is at
most $\eta$ if every $M\in\mathcal M_S$ satisfies
$\Pr_P[M=1]\le\Pr_R[M=1]+\eta$. If $P,R$ can be coupled in increasing
order, the error is zero. The definition is one-sided.

**Lemma T (moving threshold).** Consider a finite sequence of distributions
$P_0,\ldots,P_l$ with consecutive directed errors at most $\eta_j\ge0$.
Mark any $k$ steps on which $C$ is identically 1 on the source support and
identically 0 on the destination support. If $\sum_j\eta_j<1$, then $k<Q$.

**Proof.** After any prefix with $a$ marked steps and total error $e$,
the current probability of $r\ge a$ is at least $1-e$. It is one initially.
At an unmarked step use the rank test $[r\ge a]$. At a marked step use
$[z>2a]$, which on the source is $[r\ge a]$ and on the destination is
$[r\ge a+1]$. In each case the probability loses at most the current
directed error. A positive probability of rank at least $k$ forces $k<Q$.
Only one test is charged per step.

[Lean](../../PNP/Path.lean) proves this induction for lists of equally
weighted samples, allowing repetitions and integer error counts. For
rational laws take a common denominator and round error bounds to actual
maximal positive counts. The displayed probability proof also covers real
weights. The Lean theorem itself takes the comparison assumptions as data.

**Definition.** On the grid $\{0,1,2,3\}^b$ label $v$ by
$F(v_1\bmod 2,\ldots,v_b\bmod 2)$. Let $w(F)$ be the largest number of
output changes $1\to0$ on an upward path taking unit coordinate steps
from all zeroes to all threes. Each coordinate produces only one possible
downward bit change, so $w(F)$ is at most the number of essential variables.

**Theorem W.** Suppose block $i$ has laws $Y_i,Z_i$ supported on its
positive and negative inputs respectively, with directed error at most
$\eta_i$ at test size $S$. If $\sum_i\eta_i<1$ and $C$ computes $G$ exactly,
then $w(F)<2^q$.

**Proof.** Replace the four levels of coordinate $i$ respectively by
point mass at bottom, $Y_i$, $Z_i$, point mass at top. Use product laws
at each grid vertex. The first and last transitions are increasing.
For a middle transition condition on all other blocks. The test becomes
a monotone size-$S$ test of this block, and averaging over the unchanged
marginal gives error at most $\eta_i$. Each block makes one middle
transition, including those with no change of output. The output on each
support equals its grid label. Mark the drops of a maximizing path and
apply Lemma T. This extends the ordered-distribution idea used for OR in
[Sheshadri, Theorem 17](https://arxiv.org/pdf/2608.07611v2#page=30).
The cited theorem also treats worst-case randomized error. Below we give
a separate argument for the randomized version on the general grid.

**Why $p(F)\le w(F)$.** At a pivot raise its coordinate to 1, run a
maximizing path for $F_L$ while the remaining coordinates of $B$ are 0,
then raise the pivot from 1 to 2. This drops the output. Run a path for
$F_R$ with all $A$ coordinates at 3, and end by raising the pivot to 3.
Induction proves the claim. The two theorems have different hardness
hypotheses. A larger score need not improve a finite gate count.

**Exact limit of this grid argument.** For any grid with binary vertex
labels and the above step order, a nondecreasing integer rank that rises
strictly at each drop needs at least $1+w$ distinct values. Conversely
give each vertex the maximum number of drops on any path to it. Appending
an edge verifies both inequalities and all values are between $0$ and $w$.
This is a combinatorial statement. It does not implement those ranks by
small circuits on the original input.

## 4. Randomized circuits

Let a distribution of circuits compute $G$ with error at most $\rho<1/2$
on each individual input. Every circuit in the support has size at most
$S$ and at most $q$ negations. With the same block laws and $Q=2^q$,
$$
 1+(1-2\rho)w(F) \le Q\left(1+\sum_i\eta_i\right).
$$

**Proof.** First fix one deterministic member $C$. Its transcript rank $r$
lies in $[0,Q-1]$, even if it uses fewer negations. As integer-valued
functions, $r+C$ is the sum of $[z>2j]$ and $r$ is the sum of
$[z>2j+1]$, in both cases for $0\le j<Q$. Each is therefore a sum of $Q$
monotone tests of size at most $S$.

Use the product-law path from Theorem W. On a step with directed error
$e$ the expected decrease of either sum is at most $Qe$.
On an output drop of the *target* use $r+C$, and on all other steps
use $r$. Adding the resulting inequalities cancels the intermediate
expected ranks. Thus the sum, over the marked steps only, of the
expected decreases of $C$ is at most $Q-1+Q\sum_i\eta_i$.
This holds for each member. The path was fixed independently of the
sampled circuit. Average now over the circuit distribution. Each marked
decrease is at least $1-2\rho$ because the source is supported on true
inputs and the destination on false inputs. Rearranging proves the bound.

This argument uses only expectations. The sharper strict integer conclusion
of Theorem W for exact circuits is still useful at powers of two.
