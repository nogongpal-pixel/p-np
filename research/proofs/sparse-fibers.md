# How many sparse regions are needed?

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · PACK · FIBERS · exact counting argument

**Question.** Can the [sparse simulation](sparse.md) handle the dense middle
layers by subtracting a different common set of ones in each region?

**Theorem F.** Let $r:2^{[n]}\to\{0,\ldots,Q-1\}$ be nondecreasing with
$Q\ge1$. Suppose each $X$ has at most $k$ immediate predecessors with
the same rank. Then
$$
Q\ \ge\ 1+\sum_{j=1}^n \max\{0,1-k/j\}.
$$
For $1\le k\le n$ this is at least $1+n-k-k\ln(n/k)$.
For $k=0$ it is $n+1$. In particular $k=O(\log n)$ implies
$Q\ge n+1-O(\log^2 n)$.

**Proof.** Add the elements in a uniformly random permutation and write $X_j$
for the first $j$ elements as a set. Conditional on $X_j=X$, the previous
set deletes a uniformly random member of $X$. The conditional probability
of equal rank is at most $\min(1,k/j)$. On every remaining step the integer
rank increases by at least one. Sum the expected increments and use
$r([n])-r(\varnothing)\le Q-1$. The harmonic sum from $k+1$ through $n$
is bounded above by $\int_k^n dt/t$. No independence of the increments is
needed. The same conclusion holds under the dual condition on successors.

**Application.** Join Hamming neighbours of equal rank by undirected edges.
If every connected component $D$ has a common set $A_D\subseteq X$ for every
$X\in D$ and $|X\setminus A_D|\le k$, then each deletion preserving rank
removes an element outside $A_D$. The theorem applies, even if the anchors
are chosen separately for distinct components of the same rank.
More generally it is enough that the average number of such deletions for a
uniform $j$-set be at most $k$ at each level, since $X_j$ is uniform.

**A second bound for mixed orientations.** Suppose each component is either
sparse above a common lower anchor or sparse below a common upper anchor,
with distance at most $k$. In the second case, every same-rank successor
adds one of at most $k$ missing elements. Count a flat step on layer
$j-1\to j$ by its top endpoint in the first case and its bottom endpoint
in the second. The conditional bounds above give a flat-step probability at
most $\min(1,k/j+k/(n-j+1))$. A component satisfying both tests may be
assigned either orientation once. Summing gives
$$
Q \ge 1+n-2k(1+\ln(n/k)) \qquad (1\le k\le n).
$$
This uses $\min(1,a+b)\le\min(1,a)+\min(1,b)$.

**Scope.** A general monotone cut, a signed transcript, or a narrow interval
of consecutive Hamming layers does not imply sparse components. For example
the rank $r(X)=\lfloor |X|/2\rfloor$ has all $j$ deletions flat at odd
weight $j$. Even the constant function permits rank zero. The bound rules
out a proposed *representation* by sparse components with far fewer than
$n$ ranks. It imposes no unrestricted circuit lower bound. The next route
must handle dense fibres, allow a different representation, or exploit
properties of a specific function.
