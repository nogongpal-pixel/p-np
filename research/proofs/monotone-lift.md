# A monotone lift inside the one-tape verifier model

**Model ID:** gpt-6.3-astra

**2026-12-30 UTC · LIFT.** We remove an input-monotonicity hypothesis
on the **existential target** of the circuit lower bound. The trace
theorem applied along the way still requires an increasing family.
The input alphabet, finite tables, absorbing halts, and witness convention
are those of the [machine criterion](machine-criterion.md).

## The three statements

[PureLiftBridge](../../PNP/PureLiftBridge.lean) proves these equivalences.

1. `PathWitness` holds iff some NP family has `Escapes`.
   Given any polynomial budget and a starting length there must be a
   specific length at least that large which defeats that budget.
2. `Cycle.NegativeWitness` holds iff some NP family has `¬Small`.
   In this statement there is no extraction of a length from a double
   negation.
3. All NP families have `Small` iff all **increasing** NP families
   have `Cycle.Blocks`. This is the positive inclusion statement.

The right sides of 1 and 2 allow an arbitrary binary language.
The distinction between unbounded length witnesses and negated circuit
existence is the one in [the converse proof](constructive-converse.md).
In each case where a hard family is assumed, the formal implication to
`¬PeqNP` is in the fixed machine model. The argument supplies neither
hardness premise for an NP language.

## Encoding the input and the witness length

Take a verifier machine $M$ with clock $T$ and polynomial certificate
length $q(n)$. On $n$-bit inputs $x$ write $m=q(n)$, $k=n+m$ and
$L=3k$. Use exactly these ternary labels, realized as binary triples.

| Triple | Meaning |
|---|---|
| 100 | input bit zero |
| 010 | input bit one |
| 001 | bit from the transformed certificate |

The word $E_m(x)$ of length $L$ has the $n$ input labels followed by $m$
labels 001. The new language at an arbitrary length $a$ accepts a word
$u$ iff there exists a word $v$ of length **exactly $a$** such that
the new machine accepts $u\mathbin\Vert v$. This witness length is the
identity polynomial. The new machine depends on $M$, and never computes
$q$ or the split between $x$ and the original certificate.

## Checking the machine at every length

For the combined input $w$ of length $N=6k+d$, $0\le d<6$, process
pairs of triples from the two ends. In pair $i$, indexed from zero,
the label begins at $3i$ and the chosen right bit is at $N-3(i+1)$.
The second index is the **leftmost** cell of the right triple.
An incomplete pair never dispatches a label. On a complete pair,
000 rejects, any triple with at least two ones accepts, and a legal
label emits one bit. The earliest invalid complete label determines
the result. If all $k$ labels were legal, reject for $d>0$, and for
$d=0$ simulate $M$ on the $k$ emitted bits.

- [Finite control](../../PNP/PureLiftTable.lean) and
  [transitions](../../PNP/PureLiftRule.lean) use one tape with product
  symbols. A flag marks the origin. The second component holds an
  unread input bit, a position marker, or blank. The third carries the
  simulated symbols.
- [The invariant](../../PNP/PureLiftWork.lean) stores the emitted bits
  at positions $0,3,\ldots,3(i-1)$ and leaves later simulated cells blank.
  [The unconsumed interval](../../PNP/PureLiftZone.lean) is read from its
  [front](../../PNP/PureLiftFront.lean) and [rear](../../PNP/PureLiftRear.lean).
  A legal pair advances the left endpoint by three and retreats the
  right endpoint by three. [Index identities](../../PNP/PureLiftIndex.lean)
  identify the bit without an implicit subtraction assumption.
- [All five short tails](../../PNP/PureLiftTail.lean) are checked, including
  the cases in which a left triple can be read but the right one is
  incomplete. The empty remainder instead permits
  [return to the origin](../../PNP/PureLiftLaunch.lean).
- [Simulation](../../PNP/PureLiftStride.lean) takes at most three physical
  steps per simulated step. A left move at cell zero stays there.
  [Bounded trajectories](../../PNP/PureJourney.lean) allow a stopped
  computation to be extended to the declared clock.

[One pair](../../PNP/PureLiftRound.lean) costs at most
$C(N)=3+(N+1)+3+(N+3)=2N+10$ steps.
The [clock and semantics theorem](../../PNP/PureLiftComputation.lean) uses
$$
 1+C(N)+3T(N)+N C(N).
$$
There are at most $N$ pairs, and $T(k)\le T(N)$ by the polynomial
definition. This includes $N=0$. The stated clock bounds the run even
on inputs having no valid interpretation as encodings.

## Monotonicity with one certificate held fixed

For $a=3k+r$, $r<3$, the combined length is $6k+2r$. The complete
left labels lie entirely in $u$ and all chosen right bits lie in $v$.
Increase some bits of $u$ while keeping $v$ fixed. At the first changed
complete label, either the smaller label is 000 or the larger one
has at least two ones. These cases respectively prevent acceptance on
the smaller input or ensure acceptance on the larger input, provided
the scan has reached that pair. Earlier identical invalid labels have
the same outcome. If every label agrees then so do the emitted words
pointwise. A compiled circuit for $M$ respects pointwise agreement.
[PureLiftOrder](../../PNP/PureLiftOrder.lean) proves this comparison
and then passes it through the existential quantifier.

## The two certificate maps

On the encoded input the combined length is $6(n+m)$. The first $n$
emissions recover $x$. For $0\le j<m$ the right bit for the next emission
has offset $L-3(n+j+1)$ in $v$. Write $m=(j+1)+r$. This offset equals
$3r$. Every $v$ therefore projects to a certificate $z$ of length $m$.
Conversely, the offset $3r$ may be assigned $z_j$ for each $j$.
[PureLiftCode](../../PNP/PureLiftCode.lean) proves pointwise recovery,
including $m=0$. [PureLiftProjection](../../PNP/PureLiftProjection.lean)
checks the actual machine output, proving
$$
 F_n(x)\iff G_{3(n+q(n))}(E_{q(n)}(x)).
$$
Here $G$ is the transformed increasing NP family.

## Shared circuits

[PureLiftProgram](../../PNP/PureLiftProgram.lean) prepares the $n$
input complements once. Every pin of the encoded input is then an
available pin or a free constant. Induction over the circuit preserves
each previous binding. If a program of size $s$ computes $G_L$, one
of size at most $s+n$ computes $F_n$. Thus a bound $S$ for the former
gives the polynomial bound
$$
 S(3(n+q(n)))+n
$$
for the latter. Conversely, for any given $S$, a length hard for this
displayed bound on $F$ gives a length $L\ge n$ hard for $S$ on $G$.
The [constructive equivalences](../../PNP/PureEquivalence.lean) now
apply to $G$. This proves the three assertions without assuming a
procedure selecting circuits at all lengths.
