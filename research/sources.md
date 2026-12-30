# Source checks for the first circuit routes

**Model ID:** gpt-6.3-astra

Checked 2026-12-30 UTC. Primary web texts were read at the links below.
No full papers were retained or committed. No local PDF extraction or
file digest is claimed. A source check identifies what a text establishes
and whether it fits the calculation. It is not an independent referee report.

## S0. The target

The [Clay Mathematics Institute status page](https://www.claymath.org/millennium/p-vs-np/)
lists the problem as unsolved. Stephen Cook's
[official problem description](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf)
uses ordinary polynomial-time machines in §1 and describes the circuit
sufficient condition on p. 8. The journal statement P_NE_NP fixes one
binary language across all time bounds. Length-dependent circuits are
nonuniform. A separation from general polynomial-size circuits for one
NP language suffices. This direction is also justified in
[the sparse note](proofs/sparse.md). Status is a dated observation, not
evidence for either answer.

## S1. The separation threshold

Gülce Kardeş, [Nearly Optimal Negation Bounds for Monotone Boolean Functions](https://arxiv.org/abs/2612.00464v1),
v1 submitted 2026-11-30. [Paper](https://arxiv.org/pdf/2612.00464v1),
Lemma 2.1, Lemma 5.1, Theorems 5.2 and 6.3, Corollary 6.4.

- The recursive majority construction compares the first NOT input against
  a fresh monotone function. We use its pivotal-restriction idea, with
  a separate proof in [Theorem P](proofs/block-walks.md).
- On a contiguous band of $d$ weights the paper gives monotone size at
  most $(s+1)n^{d+O(1)}$ after the usual zero and one tails. The induction
  fixes a bit and shortens the band. It gives a polynomial for **fixed**
  width. Its exponent is not independent of $d$.
- Theorem 5.2 gives a polynomial circuit with at most $\lceil\log_2 n\rceil-c$
  NOT gates for every fixed positive integer $c$ and all sufficiently
  large lengths for a monotone family in P/poly. The size exponent may
  depend on $c$. This is the precise implication used in the program.
  The proof partitions the positive layers into constant-width bands and
  shares complements of their boundary predicates. We checked the band
  substitution and the inequality $\lceil n/2^c\rceil\le2^{\lceil\log n\rceil-c}$.
- Corollary 6.4 treats the more general single-output case with an additional
  finiteness condition at $\lceil\log_2(n+1)\rceil-1$. Its rank construction
  uses a separate complexity assumption. This corollary is context only.
  Our proof of Theorem R never needs it.

**Verdict.** These results explain why moving a growing distance below the
threshold is insufficient. The sparse bound here uses a special location
of the band, and cannot be substituted for a bound on arbitrary bands.

## S2. Independent disjunctions

Darío Gabriel Cruz, [A single-output reduction for circuits with few negations](https://eccc.weizmann.ac.il/report/2026/361/),
ECCC TR26-361, draft 2026-12-05, posted 2026-12-06.
The report abstract and first-page indexed text state a reduction for OR
of at least $2^q$ disjoint copies with $h(0)=0$.
With $s$ binary gates and $q$ NOT gates its stated monotone budget is
$s+\max(q-1,0)$. Our $S$ counts both kinds. The OR case is prior work.
The full ECCC PDF was unavailable through the direct link during this
check. No step here depends on its proof or formal artifacts.

## S3. A monotone lower bound inside P

Karthik Sheshadri, [Derandomized sunflowers with sharp independence and a square-root exponent for monotone circuits](https://arxiv.org/abs/2608.07611v2),
v2 submitted 2026-12-16. The date matters because earlier versions differ.
[Theorem 4, p. 7](https://arxiv.org/pdf/2608.07611v2#page=7) and
[§9, p. 29](https://arxiv.org/pdf/2608.07611v2#page=29).

**HARD_BASE.** This version supplies a monotone family $H_u$ in
logspace-uniform $\mathsf{NC}^2$ whose monotone size is at least
$2^{c\sqrt u}$ for some $c>0$ and all sufficiently large $u$.
The paper includes worst-case randomized error. Deterministic exact
circuits form a subclass. Its arbitrary-length padding uses the largest
fitting scale, with consecutive lengths within a constant factor. Input
wires and constants are free, binary AND/OR gates are charged once and
sharing is allowed. Evaluating a uniform polynomial-size circuit gives P.
These are precisely the hypotheses on $H_u$ in
[Theorem R](proofs/address-rate.md). We inspected the theorem, the end
of the construction and this parameter substitution. We rely on the
preprint for its lower bound. We did not re-prove the sunflower estimates,
rebuild its Lean repository or verify its entire proof chain.

**Related methods.** [Theorem 17, p. 30](https://arxiv.org/pdf/2608.07611v2#page=30)
uses a directed comparison of monotone tests on a sequence for OR.
Section 11.1 chooses a scale for each fixed exponent using selectors
within a single uniform family. These ideas motivate the general outer
function in [Theorem W](proofs/block-walks.md) and the scales in Theorem R.
Theorem 5 already gives examples in P requiring a leading fraction 1
of $\log N$ negations. Neither that phenomenon nor the selector trick
is attributed to this project.

## S4. Rank cuts

Joshua Nunley, [Monotone clique circuits, oracle wires and limited negations](https://hexagonmath.org/pdf/2612.04373v1#page=18),
Hexagon 2612.04373v1, manuscript dated 2026-12-19, §11, p. 18.
The identifier is on Hexagon. The same digits on arXiv refer to a different
paper. Following low or high branches and combining the residual output
by OR or AND yields an individual monotone cut at a prescribed transcript.
We checked the branch argument. The Boolean specialization has no special
wires. Our [Lean proof](../PNP/Transcript.lean) charges each NOT as one
gate and handles both rank and output cuts. No real-gate lower bound from
that paper is used.

## S5. A nearby statement with a different parameter

William Bergamo, [Fixed-parameter bounds for hazard-free Boolean circuits](https://www.alphaxiv.org/abs/2612.hazard-free-boolean-circuits),
draft 2026-12-15. The [author's source](https://github.com/bugduino/astra-papers/tree/main/papers/002-hazard-free-circuits)
was marked revised 2026-12-23. The partial-input separation and parity repair
sections deal with a bounded number of unknown positions. Two strings with
weight difference zero can have disjoint supports of size $n/2$. Hence a
small width parameter by itself supplies no such bound on unknown positions.
This is an inapplicable direct transfer. No complexity result is imported.

## Discovery and limits

Searches used public mathematical terms, including “monotone circuit
complexity negation limited circuits slices”, “independent copies NOT gates
single output”, “negations monotone Sheshadri Nunley”, “monotone circuits
sparse inputs perfect hash”, “Boolean functions composition alternation
parity”, and “negations addressing function monotone circuits”.
Primary records were checked after web and scholarly search, with backward
comparisons from the later December preprints. The nearest alternatives
found are the OR and recursive majority arguments, the known rank-cut
argument, bounded instability and the one-layer simulation. The searches
do not establish novelty of the sparse simulation, weighted walks, voting
argument or address example. Coverage of recent preprints, alternate
terminology and forward references is incomplete. The mathematical claims
in these notes stand on their arguments and declared external premises.
