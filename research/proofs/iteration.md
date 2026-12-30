# Iterating an outer function

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · PIVOT · ITERATE · combinatorial results

For a monotone Boolean function $F$ define $w_{\boldsymbol t}(F)$ as in
[the walk definition](block-walks.md), replacing each coordinate grid by
$0,\ldots,2t_i+1$, with parity as its visible bit. In an equivalent
description the visible bit starts at 0, ends at 1, and makes exactly $t_i$
falls. Interleave its unit rises and falls with those of the other bits.
Count only falls changing $F$ from 1 to 0. A scalar subscript $t$ means
all capacities equal $t$. Thus $w=w_1$. Adding capacity cannot reduce the
score since extra pairs of transitions can be appended at the end.

## Composition identity

For nonconstant monotone functions $H_i$ on disjoint sets of variables,
$$
 w(F(H_1,\ldots,H_b)) = w_{(w(H_1),\ldots,w(H_b))}(F).
$$
Indeed a path on all inputs induces in each block, after erasing stationary
steps of its output, an alternating bit word starting at 0 and ending at 1.
Its number of falls is at most $w(H_i)$. This gives the upper bound.
Conversely take a maximizing path in each block. Interleave these paths
according to a maximizing outer path, advancing each chosen block only until
its next change of output. Finish the stationary tails afterwards. The
outer drops are reproduced exactly. The same argument works with any
individual input capacities.

For a composition with $t$-input ORs as the inner functions this yields
$w_t(F)$, since $w(\mathrm{OR}_t)=t$ for $t\ge1$.

## An exact example where increasing capacity cannot remove the entire loss

Let $A,B$ be disjoint groups of $a,b\ge2$ bits, with two more bits $u,v$.
Write $A_+$ for the OR and $A_*$ for the AND of the bits in $A$, and
similarly for $B$. Put
$$
J=(A_+\land B_+)\lor(A_*\land u)\lor(B_*\land v),\qquad N=a+b+2.
$$
Every bit is essential. For every integer $t\ge1$,
$$
\boxed{w_t(J)=Nt-\min(t,a-2,b-2).}
$$

**Upper bound.** A fall of $u$ can affect $J$ only with $A$ full and
$B$ empty. A fall of $v$ requires the reverse. If either bit is never
credited, at least $t$ steps are lost. Otherwise consider their chronological
order. After a credited $u$ and before a later credited $v$, group $A$
must go from full to empty. Each transition in its count from $j$ to $j-1$
for $2\le j\le a-1$ leaves both $A_+$ and $A_*$ unchanged. At least $a-2$
falls are wasted. The opposite order costs at least $b-2$.

**Construction losing only $t$.** Keep $A$ empty and fill $B$. Use all
$t$ falls of $u$ with no effect, ending at 1. Pulse $v$ through $t$ rises
and falls, leaving it at 0. Each fall counts. With $B$ full and $v=0$,
pulse each $A$ bit individually $t$ times, returning it to 0. Every fall
counts via the first term. Now set $v=1$ and pulse each $B$ bit down and
back up $t$ times. Every fall counts via the last term. End by filling $A$.
Each coordinate has used exactly its allotted downward moves.

**Construction losing only $a-2$.** Fill $A$ and keep $B$ empty.
Use all $t$ falls of $u$ here and finish it at 1. With $A$ full, pulse
each $A$ bit down and up $t-1$ times, always restoring it before the next
bit. Now empty $A$ to one bit. The first removal counts and the intermediate
$a-2$ removals do not. Set one $B$ bit to 1 and remove the last $A$ bit,
which counts. Fill $B$, use all $t$ falls of $v$ and finish it at 1. Pulse
each $B$ bit down and up $t$ times. All these falls count. Refill $A$.
Exchanging groups gives loss $b-2$. These constructions attain the bound.

In particular for two groups of three the score is $8t-1$.
For the depth-$d$ iterated composition of this eight-variable $J$ with
independent children at every node, the score is $(6\cdot 8^d+1)/7$.
This follows from $R_0=1$ for a single variable and $R_{d+1}=8R_d-1$.

## Eventual linearity for any fixed outer function

Suppose all $b\ge1$ variables of $F$ are essential. In unrestricted
Boolean walks from zero to one, call a downward move wasted if the output
does not drop. Let $\lambda$ be the minimum waste among walks that include
at least one credited fall of every variable. This is finite: visit a
witness edge for each variable in order, using any connecting path between
edges. Each connection needs at most $b$ downward steps, and the initial
and final segments can be purely increasing. Thus $\lambda\le b(b-1)$.

A minimum-waste walk can be taken to have fewer than $(b+1)2^b$ moves:
among those minimizing waste, minimize length. Track both the current vertex
and the set of variables already credited. A repeated state would permit
loop deletion. The set grows at most $b$ times and there are only $2^b$
vertices per fixed set.

For $t\ge (b+1)2^b$, pad this walk at one credited edge per coordinate,
repeating that down-up excursion as often as necessary. Each added downward
step counts, so $w_t(F)\ge bt-\lambda$. A maximizing walk cannot miss a
variable entirely because that would lose $t>\lambda$. It therefore wastes
at least $\lambda$, proving equality. The threshold is a sufficient bound
only. Neither the composition identity nor this formula proves a lower
bound for unrestricted Boolean circuits.
