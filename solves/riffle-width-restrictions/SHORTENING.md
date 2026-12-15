# An unrestricted lower bound for exact two-block riffle rank

For \(n\ge5\), the rational two-block identity in Rossman's model requires

\[
R_{\mathbb Q}(n,2)\ \ge\ \left\lceil\frac{20n-8}{9}\right\rceil .
\]

This historical calculation improves the elementary \(2n\) bound by a linear additive term. It is compatible with a linear upper bound with a larger constant. The proof allows arbitrary rational first factors, overlapping rank-one decoders, repeated columns, and zero contributions. The definition is the one in [Rossman's Appendix C](https://users.cs.duke.edu/~br148/riffle-rank.pdf). The [previous lower bound and three-symbol construction](EXACT.md) give context.

## Two consequences of decoding

Write the nonzero dictionary columns as \(v_1,\ldots,v_r\in\mathbb Q^n\), omitting zero columns. For target \(e_b\) there are fixed matrices \(C_b,D_b\) such that for every linear functional \(x\),

\[
C_b\,\operatorname{diag}(x(v_i))\,D_b=x(e_b)I_n. \tag{1}
\]

Every nonzero \(x\) has at least \(n\) nonzero evaluations on the dictionary: take a target where \(x(e_b)\ne0\) and compare ranks. In particular the columns span. We first treat \(r=2n+s\) with \(s\ge0\). Any proper subspace of dimension \(t\) contains at most \(t+s+1\) column positions. Indeed, extend that subspace to a hyperplane by adjoining \(n-1-t\) independent dictionary columns. At most \(r-n\) positions belong to the hyperplane, using its annihilating functional in (1).

**Shortening.** Suppose \(S\) is a selection of columns, its span \(L\) excludes \(e_b\), and every surviving column lies outside \(L+\mathbb Qe_b\). Then at least \(2n\) positions survive. Work with functionals vanishing on \(L\), so the selected columns contribute zero. Take one functional with value one at \(e_b\). Equation (1) makes the shortened \(C\) surjective and \(D\) injective. Take a second functional vanishing on both \(L\) and \(e_b\) but nonzero on every surviving column. Such a functional exists over the infinite field \(\mathbb Q\) by avoidance of finitely many proper hyperplanes. Its invertible diagonal sends the \(n\)-dimensional image of \(D\) into the kernel of \(C\). Rank-nullity gives the assertion. Equivalently the two diagonals applied to that image give disjoint \(n\)-dimensional spaces. [Lean dimension lemma](WalshSupport.lean)

## A target absent from the dictionary

Suppose no column is proportional to a particular \(e_b\). In the quotient by \(\mathbb Qe_b\), take \(n-1\) dictionary columns forming a basis. Write the \(n+s+1\) remaining columns in that quotient basis. All have nonempty support. Mark the basis coordinates that occur as a singleton support of a remaining column. Let \(\ell\) be the number marked.

If \(n\le s+4\), the desired \(2n\le9s+8\) already holds. Otherwise \(\ell\le s+2\). In fact, if \(s+3\) coordinates were marked, their basis columns and one witness per mark would give \(2(s+3)\) positions in the span of those \(s+3\) original columns and \(e_b\). This space has dimension at most \(s+4<n\), so the subspace bound above allows at most \(2s+5\) positions. This counts positions even if some original columns are proportional.

Make a simple graph on the \(m=n-1-\ell\) unmarked coordinates. Ignore supports meeting a mark. From each other remaining column choose two distinct coordinates of its support and add their edge, counting duplicate edges just once. The edge count \(E\) satisfies \(E\le n+s+1-\ell=m+s+2\).

Any independent set \(S\) contains the support of no remaining column. The quotient-basis columns indexed by \(S\) therefore lift to a selection satisfying the shortening hypothesis: \(e_b\) is outside their original span, and all other columns project outside their quotient span. Hence \(r-|S|\ge2n\), giving independence number \(\alpha\le s\).

For a simple graph, \(E\ge3m-6\alpha\). In a random ordering, take vertices that occur earlier than all their neighbors. They form an independent set, and a vertex of degree \(d\) enters with probability \(1/(d+1)\). For every integer \(d\ge0\), \(12/(d+1)\ge6-d\) since \((d-2)(d-3)\ge0\). Summing gives \(12\alpha\ge6m-2E\). This is the classical Caro–Wei argument. [Probabilistic independence bound](https://www.mit.edu/~asah/papers/1805.04021.pdf)

Combining the two edge inequalities gives \(2m\le7s+2\). Since \(m\ge n-s-3\), we obtain \(2n\le9s+8\).

## Every target is present directly

Pick one column proportional to each \(e_a\), rescale these to the identity basis, and put all other \(n+s\) columns in a matrix \(V\). For a fixed target \(b\), write the contribution of the other columns at the unit functional \(x=e_a^*\) as \(U\operatorname{diag}(V_{a,*})W\), using their rank-one decoder factors. At \(a=b\) the product has rank at least \(n-1\), since the one selected direct term has rank at most one. Both \(U\) and \(W\) thus have rank at least \(n-1\). Every row of \(V\) has at least \(n-1\) nonzero entries by the support test in (1), since only one of the selected direct columns is live.

At \(a\ne b\) the product has rank at most one, since it must cancel the one direct term. Successively applying \(\operatorname{rank}(AB)\ge\operatorname{rank}(A)+\operatorname{rank}(B)-k\) for inner dimension \(k=n+s\) instead gives rank at least \(3(n-1)-2(n+s)=n-2s-3\). Thus \(n\le2s+4\), which implies \(2n\le9s+8\).

This proves \(9r\ge20n-8\) whenever \(r\ge2n\). For \(n\ge5\) a smaller exact decomposition could be padded to \(2n\) using copies of a nonzero column with zero decoder. The result just proved at \(s=0\) would force \(n\le4\). This handles smaller widths without appealing to the previous lower bound.

## Verification and scope

This is a written proof. Lean 4.36.0 and leanchecker replayed the matrix support inequality, the two-subspace dimension lemma, and the concluding counting implication. The quotient graph construction, graph independence argument, and all-direct case have written proofs. The complete riffle lower bound does not yet have an end-to-end Lean theorem. The [exact checks](check_walsh.py) include a dense 8-target example on which the support test alone is inconclusive but shortening detects failure. [Symmetric families and finite-field controls](WALSH.md)

The rank and dimension lemmas used the axioms propext, Classical.choice, and Quot.sound. The counting lemma used propext and Quot.sound. The exact checker separately verified the graph inequality on all 33,867 labeled simple graphs with one through six vertices. At \(n=5,8,64\) this early bound requires at least 11, 17, and 142 terms respectively. For later improvements see the [separate all-field paper](https://github.com/sarveshkapre/discoveries/tree/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-lower-bound).

Only the coefficient of a linear lower bound has changed. Targeting a divergent \(R_{\mathbb Q}(n,2)/n\) needs another idea: shortening alone leaves at most \(2n\) required survivors, and it can erase fewer than \(n\) independent quotient-basis columns.
