# An analytical check of Erdős #580 through order 21

Written on December 4, 2026. Edited on December 15.

This note reconstructs a range already established by others. It uses the two extremal results below.

All graphs are finite, simple and undirected. A copy means an injective edge-preserving embedding. Extra host edges are allowed.

## Target and external inputs

Write \(\mathcal P(n)\) for the assertion that an \(n\)-vertex graph with at least \(\lceil n/2\rceil\) vertices of degree at least \(\lceil n/2\rceil\) contains every tree on at most \(\lfloor n/2\rfloor\) vertices. We derive \(\mathcal P(n)\) for \(1\le n\le21\).

We use two external mathematical results.

1. **Erdős–Sós.** A graph of average degree greater than \(t-2\) contains every tree on \(t\ge2\) vertices.
2. **Riordan–Scott equality classification.** If a \(t\)-vertex tree is absent at average degree exactly \(t-2\), the host is \((t-2)\)-regular. When the tree is not a star, the host is a vertex-disjoint union of \(K_{t-1}\)'s.

The proofs are in [Wood, *The Erdős–Sós Theorem*, arXiv:2609.17877v1](https://arxiv.org/abs/2609.17877v1) and [Riordan–Scott, *A short proof of the Erdős–Sós Conjecture*, arXiv:2609.15893v3, Theorem 2](https://arxiv.org/html/2609.15893v3). Here the bound counts tree vertices. The edge formulation of Loebl–Komlós–Sós permits one more vertex.

The normalization and bipartite methods below also appear in Bruno Marquez Rivera's *Finite core reductions for the vertex formulation of Erdős Problem 580*, revision 8, dated 3 December 2026, in [Erdos580Public](https://github.com/bmr3/Erdos580Public). This note independently checks the steps needed only through order 21 and replaces tree enumeration with a leaf-count/parity argument. Earlier SAT work also covers order 21, so this is not a new numerical frontier.

## 1. Closure for paths

We first establish the path case without importing a separate tree-embedding theorem.

**Cycle closure.** Suppose \(u,v\) are nonadjacent in an \(N\)-vertex graph \(J\), with \(d_J(u)+d_J(v)\ge N\). If \(J+uv\) has a Hamilton cycle, so does \(J\). Indeed, if the new edge is used, deleting it gives a Hamilton path
\[
u=x_1,x_2,\ldots,x_N=v.
\]
The two index sets
\[
\{i:ux_{i+1}\in E(J)\},\qquad
\{i:vx_i\in E(J)\}
\]
are subsets of \(\{1,\ldots,N-1\}\) whose sizes sum to at least \(N\). A common index closes a cycle using all vertices, by traversing one section of the path in reverse.

**Path closure on all vertices.** If \(J\) has \(p\) vertices and \(d_J(u)+d_J(v)\ge p-1\), adding \(uv\) preserves the existence of a Hamilton path. Adjoin one universal vertex. A Hamilton path becomes a Hamilton cycle, and the two degrees now sum to at least \(p+1\), the new order. Apply cycle closure and remove the universal vertex.

**Longest-path closure.** The same degree condition \(d_J(u)+d_J(v)\ge n-1\), for a graph of order \(n\), preserves its maximum path order. Take a longest path \(P\) in \(J+uv\), with \(p\) vertices. Only the case using \(uv\) needs attention. The vertices \(u,v\) have no common neighbor outside \(P\), since such a neighbor could replace that edge and lengthen \(P\). Their combined degree outside \(P\) is therefore at most \(n-p\), so
\[
d_{J[V(P)]}(u)+d_{J[V(P)]}(v)\ge p-1.
\]
The preceding path-closure statement gives a Hamilton path in \(J[V(P)]\).

Now let \(|G|=2k\), and select \(k\) vertices of degree at least \(k\). Add all missing edges among these vertices. Every addition meets the longest-path closure condition because its endpoint degrees sum to at least \(2k>2k-1\). The resulting clique of order \(k\) has an edge to an outside vertex. Each selected vertex already had at least \(k\) neighbors and only \(k-1\) possible neighbors inside the selected set. Consequently the enlarged graph contains \(P_{k+1}\). Closure transfers a path of at least that order back to \(G\). In particular, every path on at most \(k\) vertices occurs.

## 2. Normalize a hypothetical non-path counterexample

Fix a non-path tree \(T\) of order \(k\), and choose a \(T\)-free graph satisfying the hypothesis on \(2k\) vertices with the fewest edges. Let \(L\) be its actual set of vertices of degree at least \(k\).

If \(|L|\ge k+2\), deleting any edge leaves at least \(k\) such vertices, a contradiction. If \(|L|=k+1\), every edge must join two degree-\(k\) vertices of \(L\). Otherwise deleting it loses at most one high-degree vertex. Hence these \(k+1\) vertices form \(K_{k+1}\), which contains \(T\), again impossible.

Thus \(|L|=k\). Its complement \(S\) has size \(k\) and is independent, since an edge in \(S\) could be deleted. Every vertex in \(L\) has degree exactly \(k\). A vertex of larger degree has a neighbor in \(S\), and that edge could be deleted. Vertices of \(S\) have degree at most \(k-1\) by definition.

Put
\[
H=G[L],\qquad m=e(H),\qquad B=G[L,S],\qquad E=e(B).
\]
Counting degrees in \(L\) gives
\[
2m+E=k^2,\qquad e(G)=k^2-m. \tag{1}
\]

Since \(T\) is absent, Erdős–Sós gives \(e(G)\le k(k-2)\), hence \(m\ge2k\). Equality would make \(G\) \((k-2)\)-regular by the equality classification, contradicting degree \(k\) on \(L\). Therefore
\[
m\ge2k+1,\qquad \overline d(H)=\frac{2m}{k}>4. \tag{2}
\]

**Leaf extension.** If a partial embedding omits only original leaves whose parents are already mapped into \(L\), it extends to all of \(T\). Before any remaining leaf is added, at most \(k-1\) vertices are occupied, including its parent's image. That parent has degree \(k\) and therefore an unused neighbor. Add the leaves one at a time.

Let \(F\) be obtained from \(T\) by removing all its leaves. If \(F\) embeds in \(H\), leaf extension embeds \(T\). A singleton \(F\) embeds immediately. For larger \(F\), we may apply Erdős–Sós to \(H\).

## 3. All even orders at most 18, and most trees at order 20

A non-path tree has at least three leaves. For \(k\le9\), its core \(F\) has at most six vertices. Equation (2), together with Erdős–Sós, puts every such core in \(H\), a contradiction. The path case was settled in Section 1. Small singleton targets are immediate.

For \(k=10\), exactly the same argument handles every tree with at least four leaves. Only three-leaf trees remain.

## 4. Two elementary bounds for a bipartite graph

A tree with bipartition sizes \(a,b\) embeds, with the prescribed orientation and any specified root image, in any nonempty bipartite graph whose first-part degrees are at least \(b\) and second-part degrees at least \(a\). Grow the rooted tree one vertex at a time. At every step fewer than the entire target part are occupied.

**Peeling bound.** A bipartite host with part sizes \(x\ge a,y\ge b\), containing no such nonempty minimum-degree subgraph, has at most
\[
(b-1)x+(a-1)y-(a-1)(b-1) \tag{3}
\]
edges. Repeatedly delete a vertex below its respective threshold. Stop when one part first has size \(a-1\) or \(b-1\). For example, if the first part reaches \(a-1\), and \(z\) vertices of the second part remain, the edges deleted at first-part vertices contribute at most \((b-1)(x-a+1)\), those deleted at second-part vertices at most \((a-1)(y-z)\), and the final graph at most \((a-1)z\). Their sum is (3). The other stopping event is symmetric.

For host parts of size 10, (3) is
\[
P_{10}(a,b)=10(a+b-2)-(a-1)(b-1).
\]
Thus an oriented tree with part sizes \(4,3\) is forced by more than \(44\) edges.

**A leaf sharpens the \((5,3)\) bound to 50.** Let \(Q\) have first-part size five, second-part size three, and a leaf in its first part. In a balanced \(10+10\) host omitting oriented \(Q\), delete this leaf and peel at thresholds three and four.

If no subgraph survives, (3) gives at most \(44\) edges. Otherwise let the surviving part sizes be \(x,y\). Every surviving second-part vertex has original degree exactly four, all its neighbors in the surviving first part. To see this, embed \(Q\) minus the chosen leaf with its parent at that vertex. Original degree at least five would supply an unused neighbor and complete \(Q\). The surviving minimum degree four gives equality and forces all neighbors to survive. Also \(x\ge4\).

Count each deleted edge at its first deleted endpoint. Surviving edges contribute \(4y\). Deleted second-part vertices contribute at most \(3(10-y)\). A deleted first-part vertex has no neighbor in the surviving second part, so contributes at most \(\min(2,10-y)\). Hence
\[
e(B)\le4y+3(10-y)+(10-x)\min(2,10-y)
\le30+y+6\min(2,10-y)\le50. \tag{4}
\]
The last maximum occurs at \(y=8\). For \(y\le8\) the expression is \(42+y\), and for \(y\ge8\) it is \(90-5y\).

## 5. All three-leaf trees at order 20

The tree identity
\[
\#\text{leaves}=2+\sum_{d_T(v)\ge3}(d_T(v)-2)
\]
shows that a three-leaf tree has exactly one vertex of degree three and all other nonleaves have degree two. It is a spider with positive leg lengths \(\ell_1,\ell_2,\ell_3\) summing to nine. Its leaf-deleted core \(F\) has seven vertices, has maximum degree at most three, and is not a star.

If \(m\ge26\), then \(H\) has average degree greater than five, so contains \(F\). If \(m=25\) and \(F\) is absent, the equality classification would express the ten vertices of \(H\) as disjoint six-vertex cliques, which is impossible. Thus a counterexample must satisfy
\[
21\le m\le24,\qquad E=100-2m\ge52. \tag{5}
\]

There are only two parity patterns for the three legs, and no list of tree representatives is needed.

- **Three odd legs.** Color the center in part \(A\). The tree's part sizes are \(|A|=4,|C|=6\), with all three leaves in \(C\). Delete those leaves. The remaining tree has part sizes \(4,3\). Put its four-vertex part in \(L\), and its other part in \(S\). Every removed leaf then has a parent in \(L\), so a reduced-tree embedding extends. Bound (3) says its absence requires \(E\le44\), contradicting (5).
- **One odd leg and two even legs.** The original parts both have size five. The two even-leg endpoints have the center's color. Delete those two leaves. The remaining tree has parts of sizes three and five, and the endpoint of the odd leg remains a leaf in the five-vertex part. Put that five-vertex part in \(L\). The deleted leaves have parents in \(L\). Bound (4) therefore says absence requires \(E\le50\), again contradicting (5).

These alternatives exhaust the spiders, proving \(\mathcal P(20)\).

## 6. Smaller target trees and odd orders

Any tree with fewer than \(k\) vertices can be enlarged to a \(k\)-vertex tree by repeatedly attaching leaves. Restricting an embedding of the enlargement gives the original tree. Thus the exact-order arguments imply the “at most” targets.

For order \(2k+1\), the hypothesis means at least \(k+1\) vertices have degree at least \(k+1\). Delete any one vertex. At least \(k\) of those vertices remain, each still of degree at least \(k\). Applying \(\mathcal P(2k)\) proves \(\mathcal P(2k+1)\).

Therefore the derivation covers orders 1 through 21.

## Scope

The argument uses no enumeration of the 106 ten-vertex tree types. It depends on the Erdős–Sós theorem and its equality classification. The unrestricted problem remains open. This supplement gives a written argument. The Lean modules in this package accompany the separate orders 28 through 33.

## References

1. D. R. Wood, *The Erdős-Sós Theorem*, arXiv:2609.17877v1, 15 September 2026, Theorem 1. <https://arxiv.org/html/2609.17877v1>
2. O. Riordan and A. Scott, *A short proof of the Erdős-Sós Conjecture*, arXiv:2609.15893v3, 8 October 2026, Theorem 2 and Section 1. <https://arxiv.org/html/2609.15893v3>
3. B. Marquez Rivera, *Finite core reductions for the vertex formulation of Erdős Problem 580*, revision 8, 3 December 2026, especially the normalization, density and bipartite sections. [Public snapshot 77e1c7857e60](https://github.com/bmr3/Erdos580Public/tree/77e1c7857e60249344d0968e4852c96af2d2acd6).
4. LeeMarshall1113, *Erdős problem #580 (vertex form) holds for n <= 21*. [Initial result commit e290573fb84b](https://github.com/LeeMarshall1113/ai-math-results/commit/e290573fb84b743ca5317f4e18f0c48ba92e1df1) and [audited snapshot e4a7e4348e43](https://github.com/LeeMarshall1113/ai-math-results/tree/e4a7e4348e43dad198f2a60001823b03282c247b/results/erdos-580).
5. R. Zeraoulia, *Certified SAT Verification of the Vertex Formulation of Erdős Problem #580 for Orders at Most 19*, posted 16 July 2026. <https://www.preprints.org/manuscript/202607.1163>
6. Y. Zhao, *Proof of the (n/2-n/2-n/2) Conjecture for large n*, Electronic Journal of Combinatorics 18 (2011), P27, Theorem 1.6. <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p27/pdf/>
7. C. Bazgan, H. Li and M. Woźniak, *On the Loebl-Komlós-Sós conjecture*, Journal of Graph Theory 34 (2000), 269-276, Theorem 4. This provides a separate published path theorem. Section 1 above instead proves the needed special case directly. <https://www.lamsade.dauphine.fr/~bazgan/Papers/JGT00.pdf>
