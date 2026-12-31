# Bounded arithmetic tests on the actual tape

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/98e4a3aa11819ba4f34710955abd171dccd0812e/PNP) · UNIVERSAL · [Phase 11](../records/2026-12-31-universal-language.md)

The verifier of the [fixed language](universal-language.md)
uses a finite number of indices in $0,\ldots,N$ on words of length
$N$. Its address expressions can be much larger than $N$. This note
traces the implementation of those tests to the same uniform machine
used in `InP`.

## Compiling one finite command

* A [head control](../../PNP/PureHead.lean) has finitely many keys and
  labels. A step reads the chosen key's position on the read-only
  word, observes the left boundary and moves this position. Motion
  stays within $[0,N]$, with the missing symbol at $N$. On the
  [one-tape machine](../../PNP/PureHeadsMachine.lean) the input
  letter, the origin mark and the individual marker bits share
  a cell. Coincident positions are allowed. Scanning to a marker,
  replacing only that marker and returning to zero takes at most
  $2N+3$ transitions. Initialization costs one. Thus a bound $t(N)$
  becomes [`1 + (2*N+3)*t N`](../../PNP/PureHeads.lean).
* A [command](../../PNP/PureCursor.lean) names fixed registers and
  has Boolean exits. An until loop continues while its body returns
  false. The [assembler](../../PNP/PureControl.lean) allocates the
  labels, edges and keys from this fixed syntax. `compile_exact`
  retains the charged bound on commands. Termination and the time
  polynomial come from the individual command proof.
* [`Checks k P`](../../PNP/PureCursorCheck.lean) gives one command
  and a polynomial independent of the input and store. On a valid
  store it restores the first $k$ positions, leaves a valid store
  and returns true exactly for $P$. Higher positions
  may have arbitrary valid initial values.

## Expressions, overflow and zero

[Copying](../../PNP/PureCounterCopy.lean) uses temporary registers
that are first emptied. [Debit](../../PNP/PureCounterDebit.lean)
starts with a bounded proposed result. Spending past zero records
overflow. [Repetition](../../PNP/PureCounterRepeat.lean) preserves
the outer counter by quantifying over the base address of scratch
space. This matters when the same register supplies both factors.
Testing the remaining value and the flag implements exact natural
comparisons even for a sum or product exceeding $N$.

A [`Term`](../../PNP/PureTerm.lean) has a stable value and a
test for its graph against a register in every larger context.
The value need not fit a register. For example, testing $a b=i$
with $i\le N$ by guessing two bounded factors alone would lose
$a=0,\ b>N,\ i=0$. The [multiplication proof](../../PNP/PureDigit.lean)
includes zero factors before relying on bounds for positive factors.
The test for a true input bit needs a valid address and therefore
fails on an out-of-range read.

## Application

[Contexts](../../PNP/PureContext.lean) retain the visible variables
and allow fresh positions under quantifiers. The [resulting rules](../../PNP/PureContextVar.lean)
give tests for arithmetic locations, equality with the word length,
access to individual bits and bounded quantifiers. A closed `Holds`
proof yields `InP`. This is a collection of composition theorems.
Each application must still derive its particular closed test.

For $U$, [each address](../../PNP/PureUniversalPorts.lean)
uses five multiplications by one plus a register and fixed further
arithmetic. [Initial](../../PNP/PureUniversalInitial.lean) and
[transition](../../PNP/PureUniversalAction.lean) conditions have
fixed quantifier depth. The final [closed proof](../../PNP/PureUniversalCheck.lean)
tests arbitrary full words, including length zero.
