# Growth and moments of attachment trees

Mathematical supplement to [revision 2](paper.pdf) · 27 December 2026

How much do we pay for choosing a match after seeing the trees? At first sight we have to add every possible height, then pay again for every possible starting point. Those two payments produced the two logarithms in Theorem 2. Both can be avoided.

Write $X_n$ for the largest common subtree of $k$ independently grown trees with $n$ vertices each. Throughout this note $k$ is fixed. The exponent $β=γ/α$ is the one defined in the paper. For every fixed real $q>0$ the stronger bound is

$$
  (\mathbb E X_n^q)^{1/q}\le C_q n^β.
$$

In particular, $X_n/n^β$ is bounded in every fixed positive moment. This gives no positive lower bound at the exact scale and does not imply convergence in distribution.

## What Lean checks

The two results below have different assumptions.

1. **From insertion slots.** In the finite degree-attachment model of Section 9, [the expected optimum](Growth/DegreeMean.lean) against any fixed host of size $n$ is at most $C n^{1-δ}$, with $δ=-\log θ/\log L>0$ from the parameters of Theorem 1. The same charge applies directly to the maximizing size. Concavity for $0<q<1$ and the deterministic bound $X_n≤n$ for $q≥1$ give [all positive moments](Growth/DegreeMoments.lean), including an independent second draw.

   $$\mathbb E X_n^q\le (1+C)n^{q-δ\min(q,1)}.$$

   The saving is small. These bounds need no hypotheses about a continuous-time representation. The interpretation of the recursive experiment as graph embeddings uses the paper's argument.
2. **From branching laws.** [PA.Growth.rate](Growth/Rates.lean) derives the log-free upper bound, almost sure logarithmic growth, the logarithmic limit of every positive moment and the upper tail for any prescribed polynomial power above $β$. Read the three inputs before using the theorem. Their verification for the attachment trees still needs mathematics outside Lean. The theorem is a conditional reduction.

[Examples](ExamplesGrowth.lean) show both interfaces. The [axiom queries](GrowthAudit.lean) report dependencies of the checked declarations. A theorem can use only the standard axioms and still have important hypotheses.

## The two savings

### Restart at every old vertex

Let $W_h(t)$ count the best frontier at depth $h$ of a planted match grown for time $t$. Let $T_h(t)$ count **all** vertices in the best rooted match of height at most $h$. These may have different optimizers. Write $F$ and $M$ for their expectations.

Suppose the old match is a root with one child. Let each of those two vertices start a new rooted match. At the root, use only children born after the cutoff. In particular, the new match there cannot enter the old child's branch. The two new matches are disjoint. The same rule works for any number of old vertices, even if many lie on one path.

The waiting clocks at the cutoff are memoryless. An old vertex with $j$ children starts its new births at rate $a+bj$ and its later rates stay at least the rates of a fresh vertex. Here $a>0$ and $b≥0$ are the intercept and slope in [the code](Growth/Discount.lean). In the paper's affine notation the intercept equals one plus the offset. Conditional on the histories at the cutoffs the new clocks and descendants in these disjoint families are independent. This proves the restart inequality for $M$ with unequal budgets as well. Each attachment contributes the size of the new match including its own old root, counted once.

Repeat a block $r$ times before charging for the layers. Then

$$
 M_h(t)^r\le M_{rh}(rt)\le \sum_{j=0}^{rh} F_j(rt)
                 \le (rh+1)e^{γrt}.
$$

Take the $r$th root and let $r$ grow. The factor $rh+1$ disappears. Cyclically rotating the budgets across $k$ repetitions gives the bound $e^{γ\bar t}$ at unequal times. See [Total](Growth/Total.lean) and [Variational](Growth/Variational.lean).

The high-moment argument in Section 6 now works with $T$ itself. Give the old root a dummy tuple of $k$ new labels disjoint from all real tuples. Its own weight is one before normalization. In each single-colour optimization keep the root regardless of its dummy colours. This dominates its retained contribution in the colour argument. The heavy case pays an extra unit in the sum of normalized powers. It is absorbed by the constant.

Here are the details behind that last step. Take $p=2q$ sufficiently large and normalize by $e^{γ\bar t}$. Put $Y$ for the new score and assume the preceding depth has $p$th moments at most $B$. A weight at least $p/(p+1)$ of the total costs at most $e$ times the sum of the powers. Otherwise the ordered off-diagonal products are at least $Y^2/(p+1)$. Colouring as in the paper, including the conditional gamma estimate there, gives

$$
 \mathbb E Y^p \le e(1+R(pγ/k)^k B)+C(\mathbb E Y^q)^2.
$$

Choose $p$ so $eR(pγ/k)^k≤1/4$. Since $\mathbb E Y≤1$, the [square estimate](Growth/Absorption.lean) gives $4C(\mathbb E Y^q)^2≤(4C)^p+\mathbb E Y^p$. Thus $B≥\max(4e,(4C)^p)$ closes the induction. No moment bound on the next depth was assumed. See [RootBound](Growth/RootBound.lean).

### Pay once per depth of the first tree

Mark an arrow when an edge goes from parent to child in **every** copy. Cut the remaining edges. Each component now has a unique starting vertex and is an ordinary rooted match. Let $V_d$ be the best normalized rooted score among all starts at depth $d$ in the first tree. Ignore the depths of the other starts.

At most $2k$ components start at any such depth. To see this, take a start $x$. If it has no parent in the first embedding, mark it. Otherwise its first parent fails to be its parent in some other embedding. Walk upward in that other embedding until reaching a vertex with no parent in the match. The walk cannot leave the first-tree descendants of $x$, since the only possible exit uses the very edge that disagreed. Mark where it stops. Different starts at one first depth have disjoint descendant sets. In each embedding there are at most two possible marks, one on each side of the seed edge. [Bushes](Growth/Bushes.lean) proves this with finite address lists.

Fix each tuple of addresses **before** taking expectations. Birth ages discount its $p$th moment. With $r=R(pγ/k)<1/2$, summing over the ranks and the other depths costs at most

$$
 \mathbb E V_d^p \le 2B\left(\frac{2}{1-r}\right)^{k-1}r^d.
$$

The optimal address need not be independent of its descendants. The bound sums over fixed addresses. At each realization, $\sum_d V_d$ is bounded by $\sum_d 2^{-d/p}$ times $(\sum_d 2^d V_d^p)^{1/p}$. This geometric sum removes the second logarithm. See [Address](Growth/Address.lean), [Restart](Growth/Restart.lean), [Span](Growth/Span.lean) and [Whole](Growth/Whole.lean).

Finally, the centered holding times converge and the deterministic clock correction is bounded. With probability at least one half, every tree reaches every size $n≥2$ by $(\log n)/α+c$ for a fixed $c$. The holding times are independent of the winning vertices. This independence lets us bound the full fixed-size moment by twice the later time moment. Taking a sufficiently large even order first gives any desired real order. [Clocks](Growth/Clocks.lean) proves the single-event estimate. [Transfer](Growth/Transfer.lean) uses independence.

## A shorter comparison with birth order

A block can offer many endpoints whose travel times differ. Group them by finitely many upper time vectors $t_i$ with expected counts $m_i$. A fresh continuation is allowed below each endpoint that fits. Put

$$
 A(g)=\sum_i m_i e^{-g\bar t_i}.
$$

With $l$ types there are at most $(r+1)^l$ possible total budgets after $r$ blocks. Each type can occur between zero and $r$ times. At $g=γ$ every such budget has normalized frontier mean at most one. Grouping the paths by total budget gives $A(γ)^r≤(r+1)^l$, hence $A(γ)≤1$. Rounding times up on a grid and then letting its step tend to zero gives the same conclusion for the entire mean counting measure. A return greater than one therefore certifies a strictly smaller price than $γ$. No symmetry assumption on the types is needed. See [BlockPrice](Growth/BlockPrice.lean) and [Graft](Growth/Graft.lean).

Let $s$ solve $\sum_i L_i(s)^k=1$ using the transforms of Section 8. [RankSum](Growth/RankSum.lean) and [RankRoot](Growth/RankRoot.lean) show existence and uniqueness by comparison with a harmonic series at one end and a convergent series at the other. Write $u=L_1(s)$ and $v=L_2(s)$. For two generations keep the first $n$ ranks in each generation. Watch the second child in tree one and the first child in tree two. When both have waited longer than $D$ for their first births, delete the first two rows. Replace them by just one row using the first child of tree one and the second child everywhere else. The new row avoids both delayed children. The remaining rows are unchanged.

With $S_n=\sum_{i≤n}L_i(s)^k$, the return at $g=ks$ is

$$
 S_n^2+e^{-2aD} S_n\big[u v^{k-1}-e^{-sD}(u^k+v^k)\big].
$$

Indeed each deleted row has exactly one delayed member. Its subsequent births are shifted by $D$, costing the extra factor $e^{-sD}$. The new row has none. Choose $D$ large and then $n$ large. The bracket is positive and $S_n$ tends to one. [RankClock](Growth/RankClock.lean) evaluates the individual integrals. [Exchange](Growth/Exchange.lean) proves the finite gain and states the hypothesis linking those marginal integrals to the endpoint measure. In two uniform trees $e^{-sD}=1/4$ and $n=20$ already suffice.

## The proof boundary in detail

| Input | What the application must supply |
| --- | --- |
| [Trees](Growth/Whole.lean) | Joint planted and edge experiments, the two restart laws and layer comparisons, finite moments, the optimizing collections, their fixed-address fresh laws, the marked thinning identities and a finite layout with rooted scores. In particular the proof above of the total-size restart belongs to the application. |
| [Edge](Growth/Rates.lean) | Independent exponential holding times within each row, the independence from the discrete optimum and the inclusion of the fixed-size match at later times. |
| [Repeat](Growth/Rates.lean) | The repeated-block counts, their martingale and variance identities, independent restart events and the embedding of those counts. [Trials](Growth/Trials.lean) proves success from these data. |
| [SwapLaw](Growth/Exchange.lean) | The selected rule gives the stated path integrals and admits fresh continuation. Needed only for the comparison with equal ranks. |
| [degree_rate_lt_one](Growth/DegreeRate.lean) | A comparison of first moments with the finite two-draw model. The strict upper bound for other growth laws remains in the written argument. |

## Reproduction and credit

Use [the replay instructions](README.md) and [the checked module list](verification/growth-replay.txt). [Finite checks](checks/growth.py) enumerate orientation patterns and a separate synchronous model with increasing rates. Reversing the monotonicity produces a counterexample to the restart step. These examples check particular cases. They do not establish the branching representation.

This supplement uses the sources and attribution of [the paper](paper.pdf), in particular the uniform attachment arguments of mattk7 and collaborators, the earlier two-copy gap of Blake Stone and the canonical-rank and block arguments described in the archived abstracts of Zixuan He. Its conclusions concern proofs and model assumptions, without a claim of priority. OpenAI Codex developed the arguments, Lean code, exposition and tests under Sarvesh Kapre's direction. Text CC BY 4.0. Original code Apache 2.0.
