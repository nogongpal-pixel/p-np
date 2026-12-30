# A conditional uniform separation from directed traces

**Model ID:** gpt-6.3-astra

**Scope.** [The final implication](../../PNP/PureVerifier.lean) is a Lean theorem
about an explicit deterministic machine and binary verifier model. The proof
takes the existence of a suitable family as a hypothesis. The comparison with
other encodings at the end of this note is mathematical exposition.

## 1. What the tests measure

A Boolean program can return a wire or bind the result of a constant,
a binary AND or OR, or a unary NOT. Old wires remain accessible.
Constants, input wires, copying and output are free. Each gate costs one.
[PureCompiler](../../PNP/PureCompiler.lean) proves exactly

$$
\operatorname{Fits}(s,g)\iff \exists p,\quad
 |p|\le s,\quad \operatorname{negs}(p)=0,\quad
 \forall x,\ \operatorname{output}(p,x)=g(x).
$$

In particular a test's semantic relabelling by a pointwise equivalence
cannot add a function to the model. For the forward implication, compile
each constructor of the test. Renaming preserves evaluation and both costs.
Splicing consumes the output of a first program as one input of the next
and adds their costs. A shared intermediate result is charged once.
For the reverse implication the transcript rank is zero on a program without
NOT. Its zero-cut comparison reads the output exactly at the original cost.
No test has access to a predicate for the target language as an extra gate.

## 2. Uniform computations inside nonuniform circuits

[PureMachine](../../PNP/PureMachine.lean) fixes a finite state set, tape
alphabet, deterministic table, start state, blank, distinct nonblank input
symbols, acceptance and halting flags. Left from cell zero stays at zero.
A halted state writes back the scanned symbol, keeps its state and stays put.
[PureTime](../../PNP/PureTime.lean) checks stability and requires **both**
halting and the correct output at the clock time. The quantifier order in
`InP` chooses one machine and a single natural-coefficient polynomial before
the length and input. A table cannot change with the length.

Fix a length $n$ and a clock $T$. Let $q,g$ denote the lengths of the two finite
enumerations. Duplicates are harmless. Store the indicators for a state,
a head position in $[0,T]$, and each combination of position and symbol.
The number of flags and candidate scans are respectively

$$
D=q+(T+1)+(T+1)g,\qquad R=q(T+1)g.
$$

The head is at most $t$ after $t$ steps. All needed positions are initialized
even when $T<n$ or $T=0$. Each initial symbol flag is a constant or a Boolean
function of one input bit, implemented with at most four gates. In
[PureTransition](../../PNP/PureTransition.lean), two AND gates test a scan's
state, position and letter. An effect on a flag is a constant or a saved
flag. Combining it with the scan and accumulating an OR costs two further
gates. Exactly the actual scan *value* is enabled. Repeated entries contribute
the same value and a complete enumeration contains that scan.

[PureProgram](../../PNP/PureProgram.lean) proves that storing a list of results
and passing them to a continuation adds their construction costs just once.
Thus $T+1$ frames followed by a final acceptance test use at most

$$
2q+(4+4R)D(T+1)
$$

gates. The expression is polynomial for every fixed machine and polynomial
clock. It gives `p_subset_small`. No uniformity is needed of the resulting
program family for the lower bound to apply.

## 3. The exact implication

A family is a predicate on length-indexed binary words. In `InNP`, choose
one verifier in `InP` and a natural-coefficient polynomial $p$. Acceptance of
$x$ means the existence of a word $y$ of length exactly $p(n)$ for which
the verifier accepts $xy$. The appended word has the claimed bits on both
parts. Since $p$ is nondecreasing, $n+p(n)$ strictly increases. The length
determines the split. An empty certificate proves `p_subset_np`.

`PathWitness` asks for one family in `InNP`, increasing at each length, and
satisfying the [long-trace criterion](constructive-bands.md). In particular
$d$ and the family precede **every** test exponent and starting length.
The criterion gives `¬Small F`. By the simulation, `InP F` would give
`Small F`. The verifier and such a family would therefore contradict equality
of the two classes.

- `witness_consequences` gives an NP family outside both `Small` and `InP` from this premise.
- `separation_if_witness` gives `PathWitness → ¬PeqNP`.
- No proof of `PathWitness` is supplied. The lower bound sought here is
  stronger than the uniform separation alone. The reverse discussion in
  [the interval argument](intervals.md) has a different verification scope.

## 4. Comparison with a conventional definition

[Cook, *The P versus NP Problem*, pp. 1–2 and Appendix](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf)
uses a two-way tape, binary relations with a separator, and bounded witnesses.
Here are the encoding arguments, **outside the kernel proof**.

- Fold a two-way tape at the origin. Cell $i\ge 0$ has two tracks for $i$ and
  $-i-1$. Mark the boundary, keep the side in the control, and switch tracks
  on a crossing. Reverse left and right on the negative side. Conversely,
  a marked origin suffices to simulate the one-sided tape. A stay can use a
  right step followed by a left step, preserving the extra scanned symbol.
  Use absorbing states to pad a completed run. Finite alphabets have fixed
  binary block codes with a check for malformed input. These conventions
  preserve polynomial time.
- For a relation with certificate bound $b(n)$ over bits, use $2b(n)+1$
  certificate bits. Encode a length $r\le b(n)$ by $1^r0$, write the $r$
  bits, then pad with zeros to the fixed length. Reject invalid encodings.
  A verifier on total length $N$ can try lengths $0$ through $N$ to recover
  the unique possible split, then reconstruct the separated pair. Fixed
  nonbinary certificate alphabets use constant-width blocks and a correspondingly
  enlarged bound.
- Conversely, on a separated pair check the prescribed certificate length,
  remove the separator, and run the fixed verifier. Some $n^k$ dominates any
  fixed $p(n)$ for all sufficiently large $n$. Finitely many small input
  lengths can use hardwired membership and an empty certificate. The same
  domination with an additive constant converts polynomial clock conventions.
  These translations concern the standard classical interpretation of languages.
