# Negation gates and the support of a certificate

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · ARITY · [Audited sources](https://github.com/nogongpal-pixel/p-np/tree/53add5d8bdec5057861cdfddcaa87e56da3dc93c/PNP) ·
[Projection model](projected-verifiers.md)

## A lower bound with three costs

Consider one circuit of size $s$ with $a$ NOT gates. Its projection accepts
$x$ if some certificate makes the circuit accept. A support for certificates
is a set of positions such that agreement there fixes the circuit's output
for every fixed $x$. Suppose all $n$ ordinary coordinates are essential for
the projected predicate. If it drops from true to false $k$ times on a rising
chain, there is one certificate support of size $r$ satisfying both

$$
n+r+a\le s+1,\qquad k+2^r\le 2^{r+a}.
$$

For $k\ge 2^a$ the first bound improves to $n+r+a\le s$.
All these statements allow an arbitrary total number of certificate inputs.
The second inequality alone holds for every support, without essentiality.

[The support argument](../../PNP/PureArityInputs.lean) traces determining
pins backwards through the program. A binary gate can add at most one to
the number needed, an inversion cannot add any, and a constant requires no pin.
If an ordinary pin were missing, changing only that coordinate would preserve
every fixed-certificate answer and hence the projection. Remove duplicate
certificate pins before charging them.

Choose one completed assignment for every pattern on a support. The
[potential](../../PNP/PureArityPotential.lean) is the sum of the inversion
ranks over these $2^r$ assignments. Each integer summand lies between zero
and $2^a-1$ and is nondecreasing on the chain. At a projected drop, some
representative accepted the earlier point and none accepts the later one.
At least one rank strictly increases, which proves the
[descent bound](../../PNP/PureArity.lean).

For the extra gate use a [dichotomy](../../PNP/PureArityShort.lean).
Either at most $s-a$ pins determine the output or each pin has a preferred
value which can replace the current bit without losing acceptance.
In the induction, if a binary gate is needed and an argument also survives
in the continuation, the repeated pin saves a slot. Otherwise preferred
directions can be passed back through the gate, reversing them at NOT gates.
In the preferred case the certificate can be fixed once, so the deterministic
bound gives $k<2^a$. This proves the [improvement](../../PNP/PureArityStrict.lean).
For example, with one inversion and $2^d<k$ it gives $s\ge n+d+2$.

## Sharpness at four bits and at all inversion budgets

The [four-bit test](../../PNP/PureAritySharp.lean) is the projection in $y$ of

$$
(x_2\lor(x_0\land y))\land\neg(x_3\lor(x_1\land y)).
$$

It uses six gates, one inversion and one witness bit. Two descents and four
essential pins force six gates with just one inversion, even for longer
certificates. With two inversions a five-gate deterministic program works.
Five is the unrestricted minimum. Removing the excess-descent premise
from the strengthened gate bound gives a false statement.

For the parity of the initial run of ones at length $2m$, the
[exact criterion](../../PNP/PureArityExact.lean) for at most $a$ inversions
and at most $r$ supporting certificate bits is $m+2^r\le 2^{r+a}$.
There is no restriction on the total number of gates in this criterion.
The deterministic version is $m<2^a$. For every pair of budgets equality
is attained at some even length. This language has a linear time bound.

For necessity use the chain of prefixes of ones. For sufficiency separate
the $m$ possible odd stopping points into blocks of $2^r$.
Assign [labels](../../PNP/PureArityCodes.lean) in reverse order under
coordinatewise comparison. In each block the two upward closures at
the odd and following even prefix, each paired with its label, detect
an accepting interval. [Unused positions](../../PNP/PureArityBands.lean)
are omitted. There is room for $2^a-1$ blocks and a final empty level.
[Fold the ordered levels](../../PNP/PureArityFold.lean) in half at the
middle closing test. One negation selects the half for all levels at
once. Repeating this yields the claimed cost.

## How much these statistics can prove

For any table respecting pointwise equality, each change on a rising chain
costs at least one unit of Hamming weight. Between drops a rise is necessary.
Thus $2k\le n+1$. The [complementary prefix language](../../PNP/PureArityBarrier.lean)
is in P, uses every pin and attains this ceiling at every length.
Consequently any criterion preserved when full arity is retained and
every previously attainable drop count remains attainable, if realized
in NP, is already realized in P. This conclusion allows criteria about
several lengths. It says nothing about criteria involving the locations
of changes or the cost of monotone subcircuits.

For the deterministic background see [Markov, 1957, pp. 917–919](https://www.mathnet.ru/php/archive.phtml?jrnid=dan&option_lang=eng&paperid=22436&wshow=paper)
and the [CSLib statement](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/Inversion/Markov.html)
`exists_computes_notCost_le_iff`. The latter treats exact deterministic
inversion cost for multi-output operators. Here the projection is existential
and the output is a single bit. No result from either source is an assumption
in the Lean argument. No claim of novelty is intended.
