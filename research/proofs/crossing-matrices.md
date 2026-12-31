# Crossing sequences on one fixed increasing family

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/e2a38dae8193331e0ceb3953684da3e8911b7376/PNP) · CROSS · [Uniform transfer](window-witness.md)

## Statement

For every NP language $G$, one increasing NP language $F$ with
certificates of **exactly the input length** has the following properties.

* The [triple encoding](../../PNP/PureTriangleLift.lean) of a word $x$
  of length $n$ and width parameter $p(n)$ has length $108(n+p(n))$.
  For an appropriate polynomial $p$, membership of $x$ in $G$ is
  equivalent to membership of that encoding in $F$.
  Both a polynomial-time decider and a polynomial-size general circuit
  family for $F$ would give the respective resource for $G$.
* For every $k$, $F$ contains [two comparison matrices](../../PNP/PureTriangle.lean)
  on words $U(\beta,x,y)$ of length $N=108(k+1)$ where $x,y$ have $k$
  bits. The answer is one for $x>y$ lexicographically, zero for $x<y$,
  and $\beta$ on the diagonal.
* For all sufficiently large $k$ and $s>0$ with $4s\le k$, a deterministic
  one-tape machine with at most $2^s$ states which halts within $t$
  steps and decides $F$ at length $N$ satisfies

$$
N^2\le 432\,s\,t.
$$

The threshold for $k$ is independent of the choice of machine.
Correctness at this single length is enough and there is no bound
on the alphabet in the inequality. The [proof](../../PNP/PureCrossQuadratic.lean)
uses a one-sided tape with a stationary move and absorbing halts.

## Counting and pasting

Use the $J=54(k+1)$ consecutive cuts beginning at $27(k+1)$.
For each such cut the [left half](../../PNP/PureTrianglePins.lean)
of $U(\beta,x,y)$ is independent of $y$ and the right half is
independent of $x$. The cut locations lie inside the input. For
each cut, record the state just after every crossing. Directions
alternate because the head starts on the left.

If diagonal words $U(\beta,x,x)$ and $U(\beta,y,y)$ have equal
sequences at a cut, [splice the runs](../../PNP/PureCrossSplice.lean)
at that cut. Each half follows its own original computation until
its next crossing. The final half determines the answer. Since both
diagonal answers equal $\beta$, both mixed words must also have that
answer. Correctness on the whole length then implies $x=y$ pointwise.
Elapsed times of the halves may differ. The proof uses their actual
halting states and the stability of a halted computation.

With at most $C$ states there are at most $\sum_{i<L} C^i$ histories
of length less than $L$ per cut. Thus on each diagonal at most
$J\sum_{i<L} C^i$ indices can have a short history somewhere.
Every remaining index costs at least $JL$ steps since each step crosses
at most one of these cuts. This gives [a bound on the number of
long runs](../../PNP/PureCrossBound.lean), as well as a common hard
index for the two diagonals under a stronger counting inequality.

For $C\ge 2$, $JC^L\le 2^k$ suffices for the time bound $JL\le t$.
Take $C=2^s$, $u=\lfloor k/4\rfloor$, and write
$k=u+sL+j$ with $0\le j<s$. For $s\le u$ this gives $k+1\le 2sL$.
Eventually $J\le 2^u$, so
$N^2=216(k+1)J\le 432sJL\le 432st$.

For [verification](../../PNP/PureCrossVerify.lean), assume halting by
$t$ on every concatenation of an $N$-bit word with an $m$-bit certificate
and the correct existential projection. On the positive diagonal,
select an accepting certificate for each of the finitely many words
in the comparison. The right half supplies its entire certificate
when pasting. Two spliced acceptances are again impossible off the
diagonal in both orders. The same bound follows with arbitrary $m$,
in terms of $N$, the length **before** appending the certificate.

For background on crossing sequences, splicing and a quadratic lower
bound in an off-line one-tape model, see
[F. C. Hennie (1965), Theorem 1, pp. 557–558](https://www.eecs.tufts.edu/~aloupis/comp260/lectures/hennie-1965.pdf#page=5)
and [the application at pp. 567–569](https://www.eecs.tufts.edu/~aloupis/comp260/lectures/hennie-1965.pdf#page=15).
The formalization checks its own machine conventions and constants.

## What the growth rate settles

A [fixed NP language](../../PNP/PureCrossResistant.lean) realizes the
finite obstruction on an entire tail of windows for each decider frame
with time $o(n^2)$. Indeed choose $s$ once to cover the fixed state cap
and then one sufficiently large $N$ violating the inequality for that
clock. Every longer window includes that length.

There is also [one increasing language in P](../../PNP/PureLimit.lean)
with both matrices. Fix all outer certificate bits to zero in the lifted
verifier. On the comparison words there are no open outer slots and
[the same labels survive](../../PNP/PureLimitFixed.lean). The fixed
suffix admits a polynomial-time preparation. One common budget covers
a decider and an [input-length verifier ignoring its entire certificate](../../PNP/PureLimitWidth.lean).
For that same language and budget the subquadratic obstruction holds
with either zero or input-length certificates.

At zero width each verifier already decides the original input on its
window. The same budget therefore dominates itself for all windows.
This refutes the general promotion of the subquadratic obstruction to
arbitrary polynomial opponents while keeping the resources and width.
It gives no such self-domination theorem at width $n$.
