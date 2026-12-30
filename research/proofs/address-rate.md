# A tunable negation requirement in a polynomial-time family

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · PIVOT · RATE · deduction using an external preprint

**Main comparison.** In a fixed construction where every bit is essential,
one can vary the leading fraction of $\log_2 N$ NOT gates required for
polynomial-size computation. The functions themselves belong to P.
This is a test for proposed methods of proving lower bounds, not a
separation. The claim of a matching leading term uses
[Sheshadri v2, Theorem 4](https://arxiv.org/pdf/2608.07611v2#page=7).
The primary statement and its parameter substitution are checked in the
[source notes](../sources.md). No independent verification of the entire
external proof or claim of priority is intended.

Use binary gates, exact computation, free constants and arbitrary fan-out
as in [Lemma C](block-walks.md). All logs here are base 2. Take a fixed
positive rational $\gamma$, and put
$$
 k=\lfloor m/2\rfloor,\qquad D=\binom{m}{k},\qquad
 L=2^{\lfloor\gamma m\rfloor},\qquad N=(m+D)L.
$$

**Theorem R.** There is a single monotone family $G$ in P, depending on
$\gamma$ but not on the polynomial exponent, with all inputs essential.
Put $\theta=\min(1,2\gamma/(1+\gamma))$.
For every fixed $A>0$, every circuit of size at most $N^A$ computing $G_N$
needs at least
$$
  \theta\log N-O_{A,\gamma}(\log\log N)
$$
NOT gates. There exist polynomial-size circuits for the same family with at
most $\theta\log N+O_\gamma(\log\log N)$ NOT gates. Both statements hold
at all sufficiently large lengths, with the extension in Section 5.

This quantifies one family across all fixed size exponents. It does not
promise the upper bound inside an arbitrarily small exponent $A$.
The same leading lower bound holds if circuits are randomized with a fixed
worst-case error $\rho<1/2$, allowing the additive constant to depend on
$\rho$. Each circuit in the distribution must obey the two budgets.

## 1. Weighted walks for a selector

Use [the address function](witnesses.md) $A_{m,k}$. Assign each address
coordinate capacity $r$ and each data coordinate capacity $t$, both positive.
For $1\le k<m$ write $W(r,t)$ for its [walk score](iteration.md). Then
$$
\boxed{\quad
 \frac{1}{4}t\min(D,mr)\ \le\ W(r,t)\
 \le\ mr + t\min(D,mr+1).
\quad}
$$

There are at most $mr$ address falls. Each newly visited weight-$k$
address after the first requires at least one address fall between visits.
At a data fall the label can drop only if the address selects that datum.
This proves the upper bound.

For the lower bound choose $s=\lceil r/2\rceil$ independent uniform
permutations of the address coordinates. In each permutation visit the
$m$ consecutive cyclic windows of length $k$ in order, omitting the return
to the first. These windows are distinct because $1\le k<m$. Moving from
one to the next removes a single bit and introduces a single bit. Each bit
is removed at most once in that traversal. Connect consecutive traversals by
removing and adding the two set differences, at most one more removal per
coordinate for each connection. The first window is reached from zero using
only rises. Thus each coordinate has used at most $2s-1\le r$ falls.
After visiting the windows, it can be brought to 1 and any remaining
capacity can be used by down-up pairs.

A fixed $k$-set is visited as a window with probability $m/D$ per
permutation by symmetry. The expected number of distinct windows is
$D(1-(1-m/D)^s)\ge\frac12\min(D,ms)\ge\frac14\min(D,mr)$.
Here $1-e^{-u}\ge\min(u,1)/2$ for $u\ge0$ by concavity on $[0,1]$
and monotonicity afterwards. Choose a sequence attaining at least the
expectation. On the first visit to each selected address pulse its datum
from 0 through $t$ up-down pairs. Each fall is credited. Bring every data
coordinate to its required endpoint later, using all remaining moves.
This proves the lower bound. In particular for $r=t$ the order is
$\Theta(\min(Dt,mt^2))$, since $D\ge m$.

## 2. The block

Use the following external premise only here. There is a monotone
polynomial-time family $H_u$ and a constant $c>0$ such that
$L_+(H_u)\ge 2^{c\sqrt{u}}$ for every sufficiently large $u$.
This is the deterministic consequence of Sheshadri's Theorem 4.
Uniform $\mathsf{NC}^2$ suffices for the polynomial-time condition.

Make a monotone function $B_L$ on $L$ bits. Reserve $d=\lfloor L/2\rfloor$
payload bits and one selector $s_j$ for each scale $u=2^j\le d$.
Use a bit $z$ and any extra bits after these. For sufficiently large $L$
there is room. Define
$$
 B_L=\left(z\land\bigvee_{i\ne z} x_i\right)
 \lor\bigvee_{j:2^j\le d}
 \left(s_j\land\bigvee_{\ell=1}^{\lfloor d/2^j\rfloor}
       H_{2^j}(X_{j,\ell})\right).
$$
Within a scale take consecutive disjoint chunks of the payload. Different
scales reuse the same bits. The first term uses all bits other than $z$,
including selectors. Fixing $z=1$ gives the OR of all remaining input bits,
since the scale terms vanish when all those bits are zero. Hence all those
bits are essential. The bit $z$ is essential by setting a payload bit
and no selector. At small lengths use OR instead. Setting $z=0$ and just
one selector to 1 exposes a disjunction of disjoint copies at that scale.

Apply $A_{m,k}$ to $m+D$ independent copies of $B_L$. This defines $G_N$.
Every outer coordinate is essential and each inner block attains both values,
so sensitizing each level proves essentiality of each raw bit. The construction
is monotone and uniform polynomial time: the number of outer addresses is
at most $N$, they can be listed in lexicographic order, and all the scales
use polynomially many polynomial-time evaluations in total.

## 3. Lower bound

Fix $A>0$. Choose the smallest power of two $u$ at least
$(K_A\log N)^2$, with $cK_A>A+10$. For all sufficiently large $m$,
$u\le d$, because $L$ grows exponentially in $m$ and $\log N=O_\gamma(m)$.
Restrict every copy to this same scale. With $t=\lfloor d/u\rfloor$
we obtain $b=(m+D)t$ disjoint copies of $H_u$ with outer function
$F=A_{m,k}\circ\mathrm{OR}_t$. Both $u$ and $b$ are at most $N$.

If $2^q\le w(F)$, [Theorem V](vote.md) gives
$L_+(H_u)\le TS+2T^2$ with $T=8b^2(u+1)\le16N^3$ and $S\le N^A$.
The right side is at most $16N^{A+3}+512N^6$, eventually smaller than
$N^{cK_A}\le 2^{c\sqrt u}$. Constants and unused gates in the restricted
circuit cannot increase the budgets. Thus $2^q>w(F)$.
By the [composition identity](iteration.md) and Section 1,
$$
2^q>\frac14\min(Dt,mt^2),\qquad
t=\Theta_A(L/(\log N)^2).
$$
This implies
$$
 q\ \ge\ \log\min(N,mL^2)-4\log\log N-O_A(1).
$$
When $mt\ge D$ the loss improves to $2\log\log N+O_A(1)$.
The choice of scale is a restriction for the proof. The family contains
all scales and does not depend on $A$.

For randomized circuits the same restriction preserves worst-case error.
The same numerical estimate gives $L_+(H_u)>TS+2T^2$.
The randomized variant of Theorem V therefore replaces $2^q>w(F)$ by
$2^q>(1-2\rho)w(F)/2$, changing the logarithmic bound by a constant.

## 4. Upper bound and matching leading term

For completeness a polynomial-size circuit can provide all complements of
$n$ raw bits using $\lceil\log(n+1)\rceil$ NOT gates. Compute in monotone
logic the unary thresholds of their weight, padding by zeros to length
$2^p-1$ where $p=\lceil\log(n+1)\rceil$. To invert an ordered threshold
list $T_1\ge\cdots\ge T_{2^p-1}$, take $h=2^{p-1}$ and complement $T_h$.
For $1\le i<h$, form $U_i=T_{h+i}\lor(T_i\land\neg T_h)$.
These are ordered. Invert them recursively, then use
$\neg T_i=\neg T_h\land\neg U_i$ and
$\neg T_{h+i}=\neg T_h\lor\neg U_i$. Both identities follow by the two
values of $T_h$. The empty list uses zero negations. Finally
$$
\neg x_i=\bigvee_{j=0}^{n-1}
 \left([|x_{\ne i}|\ge j]\land\neg T_{j+1}\right).
$$
The positive thresholds have polynomial-size monotone circuits by counting.
A general circuit is simulated on both polarities by De Morgan's rules.
This gives the upper bound $\lceil\log(N+1)\rceil$.

Alternatively, first provide complements of the $mL$ raw address-block
bits jointly and compute all $m$ address values $a_i$. For each $k$-set
$T$ let $b_T=\bigwedge_{i\in T} a_i$. With data-block inputs $X_T$
form the length-$L$ word
$V_j=\bigvee_T(b_T\land (X_T)_j)$.
Evaluate $B_L$ just once on $V$, supplying its complements jointly.
Output
$$
 [|a|\ge k+1]\lor\bigl([|a|\ge k]\land B_L(V)\bigr).
$$
At weight $k$ exactly one block is selected. Off that layer the threshold
guards fix the output. This costs at most
$\lceil\log(mL+1)\rceil+\lceil\log(L+1)\rceil$ NOT gates and polynomial
total size. Taking the smaller construction yields
$\log\min(N,mL^2)+O(1)$.

Since $2^m/(m+1)\le D\le 2^m$, we have
$\log N=(1+\gamma)m+O(\log m)$ and $\log(mL^2)=2\gamma m+O(\log m)$.
This proves the two claimed leading terms. For example $\gamma=1/3$
gives a limiting fraction $1/2$, and $\gamma=1$ gives 1. Even the latter
does not remove the additive gap at the separation threshold.

## 5. All lengths

For large input length $n$ choose the largest $m$ with $N_m=(m+D)L\le n$.
Use the named family on the first $N_m$ positions and OR its result with
all remaining bits. On finitely many smaller inputs use OR. The ratios
$N_{m+1}/N_m$ are bounded by a constant depending only on $\gamma$
since the central binomial coefficient increases by at most a factor two
and the exponent of $L$ increases by at most $\lceil\gamma\rceil$.
Consequently $\log n=\log N_m+O_\gamma(1)$, and size $n^A$ is at most
$N_m^{A+1}$ eventually. Set extra bits to zero for the lower bound. The
upper bound uses no new NOT gate, and the base accepts some inputs and
rejects the all-zero input. This verifies all-length uniformity and
essentiality. In formulas in the theorem, $N$ denotes the resulting
input length.
