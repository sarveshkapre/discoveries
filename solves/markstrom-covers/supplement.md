# Three restrictions on graphs avoiding cycles of power-of-two length

Sarvesh Kapre · December 15, 2026

Throughout, graphs are finite, simple and undirected. A counterexample means a graph of minimum degree at least three containing no simple cycle of length a power of two. None is produced here. The first two arguments use the structural results of [Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594), especially Lemmas 3.2 and 3.5 and Theorem 3.8. The third uses the gadgets of [Garcia](https://arxiv.org/abs/2609.04686). The accompanying paper gives the definitions for the Markström graph and the disclosure on computational assistance.

## Binary descent

Let S be a nonempty independent set of a counterexample G. Suppose every vertex outside S has either zero or two neighbors in S. For each outside vertex with two, put an edge between them in a graph K on S. Two witnesses for the same pair would make a four-cycle in G. Thus K is simple, and each vertex of S retains its original degree. A simple r-cycle in K lifts, using the distinct outside witnesses, to a simple 2r-cycle in G. So K is a strictly smaller counterexample, cubic when G is cubic.

This specializes the uniform subdivision argument. In a smallest counterexample, the binary adjacency columns on any independent set B meeting every neighborhood in at most three vertices are independent. Otherwise the support of a nonzero dependence gives S. In particular this applies to either side of a cubic bipartite graph.

Now allow a cubic bipartite counterexample of any order 2m. Let c be any valid lower bound on the order of a cubic counterexample and let d be the binary nullity of its m by m biadjacency matrix. If d is positive then

    m ≥ max(ceil(3c/2), sum over i = 0,...,d−1 of ceil(c/2^i)).

Indeed each nonzero kernel word has an independent support of size s at least c. Counting the 3s incidences with its support gives 3s/2 vertices on the opposite side. For the Griesmer sum, take a minimum word of weight δ and delete its support from all coordinates. Only that word and zero are lost in the kernel of puncturing, since a nonzero word supported there must use all δ positions. Two representatives of any other coset add to the minimum word. Inside the deleted coordinates their two weights sum to δ. Outside, they have equal weights, each at least ceil(δ/2). Induct on dimension, using that successive upward divisions by two compose. This proves the sum with δ and hence with c. The argument gives no extra restriction when the matrix is nonsingular.

## The deficit of an auxiliary graph

Choose a counterexample of minimum order n, then of minimum size among those of that order. Write H for its h vertices of degree at least four and T for its t vertices of degree three. H is independent, since an edge in H could be deleted. Every vertex has a neighbor in T, since a vertex with only higher-degree neighbors could be deleted. A vertex of T therefore has at most two neighbors in H.

Put an edge on H for each vertex of T with two neighbors in H, joining those two. The resulting graph L has no multiple edges by four-cycle exclusion. It has no power-of-two cycle by doubling, and is 2-degenerate, since any subgraph of minimum degree at least three would be a smaller counterexample. Write x for its edge count and y for the number of vertices of T with exactly one neighbor in H. Then

    4h ≤ 2x + y,   t ≥ x + y,   n ≥ 3h + (2h − x).

For a graph on r vertices with e edges call 2r − e its deficit. In an order with at most two earlier neighbors per vertex the deficit never decreases. Every prefix is itself 2-degenerate and inherits all cycle exclusions.

A direct bound for h ≥ 6 is deficit at least 5. The first four vertices have at most four edges. Equality requires a triangle with one pendant edge. The only possible fifth vertex with two earlier neighbors must join the pendant edge's two ends, since every other pair already has a common neighbor. Then every pair has a common neighbor and the sixth vertex can have at most one earlier neighbor. Any earlier failure of equality already gives deficit at least 5.

The following stronger finite bounds follow from [the layer enumeration](layers.cpp). Use the largest applicable entry.

| Minimum h | 6 | 9 | 11 | 14 | 16 | 19 | 21 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Lower bound on n − 3h | 5 | 6 | 7 | 8 | 9 | 10 | 11 |

Start with the one-vertex graph. For each retained graph add one vertex adjacent to every possible choice of zero, one or two older vertices in turn. Discard if the deficit exceeds ten. With two neighbors, the addition creates a forbidden cycle exactly when the endpoints were already joined by a simple path of length 2, 6 or 14. These are the only relevant lengths up to order 21. A common-neighbor test handles length 2. The recursive test for the other lengths forbids repeated vertices and an early arrival at the target.

The program replaces each survivor by a relabeling, retaining one copy of each identical adjacency array. Color refinement partitions vertices by neighbor counts into the current ordered cells. It then individualizes candidates in a tied cell, finishing with singleton cells that order all vertices. Twins can be interchanged. For the **coverage** argument it suffices that every returned array is a relabeling. Even if two isomorphic graphs were retained, the next layer would still try every possible pair. Conversely equality of two arrays exhibits an isomorphism. By induction the generated layer represents every graph with a suitable ordering, the three cycle exclusions and deficit at most ten. No assumption of connectedness is required.

The columns of [the output](layers.txt) are order, smallest deficit and number of retained arrays. At order 20 there are 2,056 arrays. No extension to 21 survives. Monotonicity along a degeneracy ordering now gives the last bound at every larger order. The same reasoning applied to G with one cubic vertex deleted gives an edge bound of 2n − 10 when n ≥ 22. Indeed the remainder is 2-degenerate by minimality and the deletion loses exactly three edges. These additive bounds give no resolution of unrestricted existence.

## Mixed replacements on the Markström graph

At each base vertex keep a single vertex, insert a triangle, or use Garcia's seven- or fifteen-vertex three-terminal gadget. The external edges are connected in the original pattern. In a gadget with a distinguished terminal choose which incident edge uses it. The other two terminals have the same path-length ranges relative to the distinguished terminal. This leaves eight relevant states per vertex, covering all orientations.

[The verifier](verify_mixed.py) constructs the gadgets and enumerates all simple paths between each pair of terminals. The table lists every attainable number of internal edges, including both endpoints of each interval.

| Replacement | Pair using distinguished terminal | Other pair |
| --- | --- | --- |
| Single vertex | 0 | 0 |
| Triangle | 1–2 | 1–2 |
| Seven vertices | 2–6 | 3–6 |
| Fifteen vertices | 3–14 | 5–14 |

A simple base cycle visits each replacement once. Choose one terminal path in each visited replacement. The lift is simple and its attainable lengths are every integer from the base length plus the sum of lower endpoints to the base length plus the sum of upper endpoints. Thus a window containing a power of two excludes the assignment.

Seven disjoint base triangles and three singleton vertices partition the choices. For each triangle the verifier tries all 512 states of the three vertices and keeps precisely the seven that pass its own cycle test. Each singleton retains eight. An internal node in [the tree](mixed_tree.txt) is coded by zero and branches on all remaining choices for the next block, in the order in [the data](mixed_data.json). At a leaf a positive integer selects a simple base cycle by one-based index. For that cycle the verifier computes every possible pair of sums from all unassigned blocks by adding one block's contributions at a time. For each pair, adding the assigned contributions gives a window containing a power of two. The witness cycle can vary from leaf to leaf. There is no need for the list of cycles to be exhaustive, since every cycle used is checked.

The 42,796 nodes and 37,079 leaves exclude this one level of replacements. More levels, different gadgets and other base graphs lie outside the argument.

## Verification scope

[DescentBounds.lean](DescentBounds.lean) proves the deficit, incidence and puncturing inequalities from the stated numerical premises. The combinatorial reductions above, the C++ enumeration and the Python replacement check are separate from that formalization. The [main paper](paper.pdf) addresses voltage and permutation covers, a different operation from replacing vertices.
