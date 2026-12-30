# Sparse inputs and monotone circuits

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · BANDS · SPARSE · mathematical argument with a Lean semantic check

## Result

Let $f:\{0,1\}^n\to\{0,1\}$ be monotone in the coordinatewise order.
Let $s$ be the number of gates of any circuit for $f$ over binary AND, binary
OR and unary NOT, with free constants, input wires and fan-out.
For $0\le k\le n$, define $U_k(x)=f(x)\lor[|x|>k]$.

**Theorem S.** $U_k$ has a monotone circuit of size
$2^{O(k)}(s+n+1)\log(n+2)$. The size statement is nonuniform.
In particular the cost stays polynomial if $k=O(\log n)$ and $s$ is polynomial.
The dual statement holds for $f(x)\land[|x|\ge n-k]$.

A result on sparse inputs needs the whole range of weights $0,\ldots,k$.
The familiar trick of replacing a negative literal by a threshold on all the
other bits on one fixed layer does not give correctness across this range.

## Construction

Identify a string with its support. Track the positive and complementary
wire of each intermediate value using De Morgan's laws. Swap wires for a NOT
gate. This gives an AND/OR circuit $C(p,q)$ of size at most $2s$ that is
increasing in both vectors of independent inputs and satisfies
$C(x,\bar x)=f(x)$. Its value at inconsistent pairs need not model $f$.

For $k=0$, compute $f(0)\lor[|x|\ge1]$. Suppose $1\le k\le n$. Take a family
$\mathcal H$ of colourings $h:[n]\to[k]$ such that every support of size
at most $k$ is injectively coloured by **some** $h$. For each $h$ and each
set of colours $T\subseteq [k]$, enable a branch if every colour of $T$
occurs in $x$. Use the following wires in the branch.
$$
p_i = \begin{cases}x_i& h(i)\in T,\\0& h(i)\notin T,\end{cases}
\qquad
q_i = \begin{cases}
\bigvee_{j\ne i,\ h(j)=h(i)}x_j& h(i)\in T,\\
1&h(i)\notin T .
\end{cases}
$$
The branch outputs the AND of its enabling predicate with $C(p,q)$.
OR the branches for fixed $h$ to form $M_h(x)$, then output
$$
  [|x|> k]\ \lor\ \bigwedge_{h\in\mathcal H} M_h(x).
$$
Every operation on data wires is monotone. Membership in $T$ is a fixed
design choice for a branch. Empty AND and OR are 1 and 0 respectively.

## Correctness

**No false negatives.** For any colouring choose $T=h(x)$, the set of
occupied colours. The branch is enabled and $p=x$. For each absent bit $i$,
either its colour is outside $T$, or another bit of that colour is present.
Either way $q_i=1$. Thus $q\ge\bar x$ even under collisions. If $f(x)=1$,
monotonicity of $C$ gives $M_h(x)=1$ for every $h$.

**No false positives up to weight $k$.** Fix a colouring injective on $x$.
In every enabled branch, $p\le x$ and $q\le\bar p$. Indeed, if $p_i=1$ then
$i$ is present, its colour is active, and there is no second present bit
of that colour. Therefore $C(p,q)\le C(p,\bar p)=f(p)\le f(x)$.
This single colouring rejects every false input it colours injectively.
Different false inputs may need different colourings. The order AND over
colourings, OR over masks is essential.

[The Lean file](../../PNP/Sparse.lean) formalizes the two inequalities,
monotonicity of the combined test, and the exact simulation with a tail
predicate. Its `Rails` hypothesis packages the two properties of $C$ proved
above. It assumes the colouring cover used below. It does not count gates or
prove its own instance of the P versus NP problem.

## Size, including the colouring family

A uniform independent colouring is injective on a fixed $k$-set with probability
$k!/k^k\ge e^{-k}$, using
$\log(k!)\ge\int_1^k\log t\,dt=k\log k-k+1$ (natural logarithms).
It suffices to cover $k$-sets since every smaller set extends to one.
Take $L=\lceil e^k(k\ln(n+1)+1)\rceil$ independent colourings. The probability
of missing any $k$-set is at most $n^k\exp(-Le^{-k})<1$, proving existence.

Within one colouring, prefix and suffix ORs in each colour class and an
optional final OR compute all colour indicators and all except-one indicators
with at most $4n$ binary gates, shared across masks. Each mask needs at most
$2s+k+1$ further gates. Combining all masks and colourings costs at most
$L(2^k+1)$ gates. Threshold $[|x|>k]$ costs at most $2n(k+1)$ gates by the
usual recurrence on the number of bits seen and the number required.
The total is at most
$$
2n(k+1)+1+L\bigl(4n+2^k(2s+k+2)+1\bigr).
$$
Polynomial factors in $k$ are absorbed in $2^{O(k)}$. For the dual statement
apply the proof to $f^*(x)=1-f(\bar x)$, which has a circuit of the same size
by swapping AND with OR and constants with their complements. Dualize the
resulting monotone circuit.

## What would suffice for separation

A single monotone NP language $f$ and a bound $k(n)=O(\log n)$ for which the
minimum monotone size of $U_{k(n)}$ is not polynomially bounded would imply
$\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and hence $\mathrm P\ne\mathrm{NP}$.
Indeed a polynomial general circuit family for $f$ would contradict the size
bound. The same holds if one proves the lower bound just for agreement on the
sparse inputs. No such hard family is supplied here.

The usual implication $\mathrm P\subseteq\mathrm{P/poly}$ follows by unrolling
the transition rule of a fixed polynomial-time machine for its polynomial
time bound, with a self-loop after halting. A single tape visited for $t$ steps
uses at most $O(n+t)$ cells. Encoding the state at the head permits constant
size local updates at each cell and time. A fixed finite number of tapes can
also be simulated with polynomial overhead. The converse implication from
$\mathrm P\ne\mathrm{NP}$ to a circuit lower bound is not used.
