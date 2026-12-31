# One verifier against each prescribed clock

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/888cb099f40be307833f8e9d33646212c75611c4/PNP) · HIERARCHY · [Phase 12](../records/2026-12-31-certificate-width.md)

## The order of the choices

[`DiagonalTime.all_clocks`](../../PNP/PureHierarchyPrefix.lean) supplies one
$V\in\mathrm P$. For each natural-coefficient polynomial $p$ put
$L(n)=p(n)+2n$, $C(L)=6(L+1)^5$ and $q(n)=C(L(n))$. Define

$$
F_p(x)\quad\longleftrightarrow\quad
\exists y\in\{0,1\}^{q(|x|)},\ V(xy).
$$

For **every** finite machine $M$ there is a prefix $u_M$ such that
for every suffix $w$ and every $t\le p(|u_M w|)$, the conjunction

* $M$ has halted on $u_Mw$ by time $t$, and
* the result bit at time $t$ agrees with $F_p(u_Mw)$

is false. On these inputs a correct halting answer comes strictly
after the chosen clock. The prefix can be chosen without knowing
the suffix, its length or the polynomial. The family $F_p$ is
fixed across the entire comparison with machines at clock $p$.

## How the verifier recovers both lengths

The [layout](../../PNP/PureHierarchyData.lean) requires
$N=n+C(L)$ and $2n\le L$ on the combined word. If $j>L$, then

$$
n+C(L)<6(L+1)^4+C(L)\le C(j).
$$

Thus a legal combined length determines $n$ and $L$. No machine
description or separator is needed to locate this boundary. The
first zero in a unary field determines $R$, the bound on both
state and alphabet counts. Require $2\le R\le L$ and the full
header of length $H(R)=R+1+C(R)$ to fit in the first $n$ bits.

The input to the simulated machine is all $n$ bits, including its
header. All cells at positions $i\ge n$ start blank. The certificate
only describes the run. The [position tests](../../PNP/PureHierarchyPorts.lean)
compile its [initial row](../../PNP/PureHierarchyInitial.lean) and
[time evolution](../../PNP/PureHierarchyAction.lean) into one fixed
polynomial-time verifier. On a real machine header the [soundness
proof](../../PNP/PureHierarchySound.lean) propagates the actual state,
head and symbol marks. Conversely, the [exact run](../../PNP/PureHierarchyRecord.lean)
provides a passing certificate whenever the bit at $L$ is true.
[`project_iff`](../../PNP/PureHierarchyProject.lean) identifies the
projection with this bit. Reaching a halting state by $L$ is unnecessary
for this identity. The verifier's literal clauses define its answers
on malformed words.

Use the header of the machine with the same transitions, start
and halt predicate as $M$ and the complementary output map. After
any halt by $t\le p(n)$ the original state's persistence through
$L(n)$ gives the opposite bit at the projected language. A fixed
cap can be chosen large enough for this construction for each $M$.
No program is required to print or discover its own description.

## A constant width already obstructs a given budget

Write $h_d=H(d+3)$ and $a_d=(h_d+2)^{d+1}+2h_d$.
For one common verifier budget $e$, every $d$, every $L\ge a_d$,
and every window $b\ge h_d$,
[`constant_tail`](../../PNP/PureHierarchyWindow.lean) gives

$$
\mathrm{failsAt}\bigl(e,\ n\mapsto C(L),\ d,\ b\bigr)=1.
$$

Indeed, a machine in budget $d$ has its complementary header
at **exactly** length $h_d$. Use the empty suffix. Only the
value $q(h_d)=C(L)$ is needed. The verifier is globally correct
for its own projection. The coded clock in `hard_rows` works
simultaneously against all budgets at most $d$.

A constant projection of a P verifier itself belongs to P.
[`Width.order_matters`](../../PNP/PureWidthFlat.lean) verifies
both quantifier orders explicitly. For every constant width a
decider budget suffices on all windows, whereas for every
decider budget some constant width fails on a tail of windows.
The projected language is allowed to change in the second
assertion. See the [width classification](width-threshold.md)
and a strengthening to [simultaneous collisions](suffix-collisions.md).
