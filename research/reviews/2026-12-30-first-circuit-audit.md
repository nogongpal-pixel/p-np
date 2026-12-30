# Audit of the first lower-bound attempts

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · LOWER_01 · author self-review · evidence E000025–E000040

**Verdict.** The restricted conclusions below survive this review. RATE is
conditional on the stated external result. The experiment is finite only.
No piece of evidence establishes P_NE_NP. This is a review by the author
of the notes, with mechanical checks of specified sublemmas. Neither the
review nor the software provides an independent mathematical referee.

Reviewed at [be0d28a](https://github.com/nogongpal-pixel/p-np/tree/be0d28a0bf3633c89bda1d2a37d3050d2e1d6c48)
with E000040 as the journal tip. The full integrity check listed no issues.
The original route inputs are recorded at E000004 and
[197db7f](https://github.com/nogongpal-pixel/p-np/tree/197db7f5f3ee8ee0886b78ff69107b3c86eb72d6).
The numbered evidence events pin the reviewed files. External theorem
versions and the extent of source inspection are in the [source log](../sources.md).

## 1. Circuits and paths

- **E000027, CUT.** Tried fan-out to both sides of the next NOT. Freezing
  one bit leaves just one continuation for each threshold. The prefix is
  evaluated once. A wire at threshold zero costs no gate. The size bound
  is per threshold. The constructive version uses ordinary Boolean-valued
  input wires, and proves the even/odd description without division.
- **E000028, SPLIT.** At a pivot the positive and negative slices are
  nonempty by the endpoint assumption. If the extreme ranks tie, the
  output bit breaks the tie correctly on that entire slice. A strict
  gap follows. The two restricted calls inherit upper and lower bounds
  even for noncomparable attaining inputs, by moving the *other* blocks
  in only one direction. Their free coordinates are disjoint. For majority
  of three the two children are projections, so the score is three.
- **E000029, WALK.** All unmarked steps also consume error. A marked step
  uses the old rank threshold on the true support and the next rank
  threshold on the false support, by a single comparison. At total loss
  one the survival inference is invalid. The randomized version instead
  telescopes sums of tests for a fixed deterministic member before taking
  the outer expectation. It uses pointwise success, not a single average
  success guarantee. The circuit sample does not determine the path.
- **E000030, VOTE.** The weights can correlate the positive and negative
  examples, since the signed score depends only on marginals. With at
  least as many losses as wins, pair factors to get the lower bound
  $(1-\alpha^2)^{T/2}$. The strict separation of total and individual
  weights follows from $2(u+1)>2u\ln 2$. No computational efficiency of
  selecting tests is used. The strict inequality in the randomized
  corollary relies on the strict test gap and positive $2^q$.
- **E000031, SIX.** Checked the six minimal masks and the five inter-row
  inclusions, and accounted for both orbits of possible pivots. The
  full walk does not prove the existence of a full pivot tree.
- **E000032, ADDRESS.** Each data coordinate can be charged at most once.
  Each move between two different selected addresses needs an address
  fall. The last constructed address contains a gap and is a non-window
  even for $m=4,k=2$. The promised endpoint moves remain available.
- **E000033, ITERATE.** A realizing interleaving advances one block only
  to its next visible output change. Stationary tails do not add drops.
  For the two-group construction the first and last removals can count,
  while counts from $a-1$ through $2$ are necessarily wasted. When $a=2$
  there are no middle removals. Loop deletion for eventual linearity
  keeps the credited-variable set, and extra falls can be inserted at
  a single sensitive edge per variable. This argument does not assume
  every variable is sensitive at the same vertex.

[Block proof](../proofs/block-walks.md) · [Voting](../proofs/vote.md) ·
[Witnesses](../proofs/witnesses.md) · [Iteration](../proofs/iteration.md)

## 2. Rates, restrictions and external inputs

**E000034, HARD_BASE.** Pass for the mapping of the exact versioned source
statement to the declared premise. The lower bound is taken from the paper.
The proof in that paper and any accompanying formalization have not been
independently certified here. The premise is used only for the rate example.

**E000035, RATE.** For $s=\lceil r/2\rceil$ permutations the number
of removals per address bit is at most $2s-1\le r$. The expected window
coverage uses independence between permutations only. The proof for all
exponents fixes the family *before* choosing a subblock size. Both the
lower and upper bounds are insensitive to bounded ratios of consecutive
lengths. The selector implementation reads one data block only when the
weight equals $k$. Every unselected input may still influence the
function on a different restriction. The inversion recursion has an
empty-list base case, and its signs follow by substituting the middle
threshold as either zero or one. The additive loss at $\gamma=1$ still
grows, so it cannot contradict the fixed-deficit upper bounds in S1 of
the source log. The family belongs to P.

[Parameter argument](../proofs/address-rate.md)

## 3. Sparse and dense layers

- **E000025, SPARSE.** Collisions on true inputs only increase the
  negative rail on present coordinates. On a false input, fix one good
  coloring *before* taking the OR over masks. A mask omitting occupied
  colors has $p\le x$ and is covered by the same argument. The cases
  $k=0$ and $n=k$ cause no tail error. Counting a separate circuit per
  mask and sharing prefix/suffix indicators gives the stated upper bound.
  The finite Boolean Lean variant requires a covering list of positions,
  equality tests on colors, correct monotone rails and the covering
  family on the promised region. It does not prove the random covering
  estimate or the asymptotic size.
- **E000026, FIBERS.** The predecessor of a fixed $j$-set on the random
  permutation chain is uniform among its $j$ deletions. For mixed
  orientations each edge may be assigned by its component once. Bounds
  on the top and bottom endpoints then add, even though adjacent ranks
  need not be independent. The constant-rank example violates the local
  budget when $k<n$.
- **E000036, INTERVAL.** The chosen survival mass is positive even at the
  last step. The next cut beyond a maximal feasible cut has insufficient
  mass, including when the maximal cut is $n$. A length-zero interval
  is allowed. Repeated intervals are excluded only under easy singleton
  separation. The constructive proof finds a boundary by finite induction.
- **E000037, LAYER.** At weight $j+1$ the rejection count for the
  clearing construction is **at least** $j+1$, giving strict failure
  of the threshold, even for $j=i$. At weight $i$ exactly $n-i$ positions
  leave the input unchanged. The top layer never needs one more extension.
  The final AND tests every possible larger negative layer. A single
  pair test alone need not agree throughout the band.
- **E000038, CYCLE.** A short interval is guaranteed by the sum of spans,
  without assuming independent blocks. Complementing tests on one layer
  uses at most $2n^3$ extra gates, so alternating two measures gives both
  directions with total loss less than one. When the family is outside
  P/poly, the hard layer may vary with the length and the polynomial.
  The middle-layer lifting allows arbitrary behavior on distinct points
  of weight $m$ and is monotone on the whole cube. A universal witness
  for all exponents is not needed. No such family is exhibited.
- **E000039, COVER.** The anchor test changes to the upper certificate
  test only on the true source. The latter rejects every negative input
  by monotonicity. Thresholds up to $n+d+1$ are needed because the
  boosted statistic can exceed $n$. Counting the marked step just once
  avoids a spurious extra error per threshold. The test budget grows
  with anchor count and radius. The conclusion does not prohibit
  diffuse laws generated succinctly.

[Sparse proof](../proofs/sparse.md) · [Ranks](../proofs/sparse-fibers.md) ·
[Intervals](../proofs/intervals.md) · [Concentration](../proofs/concentration.md)

## 4. Finite checks and formal scope

**E000040, FINITE.** The [code](../experiments/finite.py) decomposes
a monotone table uniquely into its zero- and one-faces at the last bit.
Each face is monotone and the lower face is pointwise below the upper.
Conversely every such ordered pair defines one table. Starting with two
constant functions at arity zero proves coverage. The numbers
$2,3,6,20,168,7581$ sum to 7780. A grid predecessor has strictly smaller
base-four index, so every possible last step is covered once. The byte
range is sufficient at the declared arities. The sparse enumeration uses
every support, labeled coloring and enabled mask. The two larger tables
are separate witnesses. No population claim extends to six variables.

The [manifest](../runs/finite-02/manifest.json) reports a dirty worktree at
execution. The execution file's before/after hashes equal the Git blob bytes
from revision `1c4a001` after SHA-256 hashing. An earlier runner attempt left
only local logs when manifest publication failed. It supplies no evidence.
A second execution reproduced the full [result](../runs/finite-02/stdout.txt)
as parsed JSON. Exact stored log bytes are preserved. The smoke tests use a
second forward recursion with orbit compression for selected formulas.

The [first constructive target list](../../verification/phase1.json) covers
the costed transcript cuts, the list path inequality, the interval
extraction and the sparse correctness implication. The proofs refer to
their exact Lean hypotheses. No limit claim, external theorem, whole-paper
result or P versus NP verdict is inferred from the axiom report.
The direct and constructor-only exports were replayed with the default
and paranoid Lean checkers and Nanoda, with no permitted axioms and 531
accepted declarations each. The two Lean binaries use related code.
An additional checker is useful for implementation diversity. It does
not decide whether the formal statement captures the intended mathematics.
