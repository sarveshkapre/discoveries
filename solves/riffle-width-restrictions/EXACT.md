# An exact rank obstruction and a sharp three-symbol example

For every field and every n ≥ 3, the ordinary two-block identity has riffle rank at least 2n. Its rational one-parameter degeneration width is exactly 2n−1. At n=3 the ordinary rank is exactly six over every field.

This is a written lower bound. The six-term upper bound has its own [Lean construction](ThreeSymbols.lean). The definition is Rossman's two-block factorization on the entire four-index tensor. Field extension preserves every already existing exact sum, so it suffices to exclude an exact sum over an infinite field. For a finite base field one can extend to its rational function field for this argument.

## The lower bound

Let v₁,…,vᵣ be the first factors, considered as vectors in Fⁿ. For each b fix the two matrices C_b and D_b whose u-th column and u-th row respectively are the two remaining factors at that b. For every functional λ on Fⁿ, contracting the first input of the identity gives

    C_b diag(λ(v₁),…,λ(vᵣ)) D_b = λ(e_b) Iₙ.                 (1)

Here e_b is a standard basis vector. Both C_b and D_b have rank n, since λ can take the value one at e_b.

The [degeneration lower bound](LIMIT.md) already gives r ≥ 2n−1. Suppose r=2n−1. Any nonzero λ is nonzero on some e_b, so (1) requires at least n nonzero λ(vᵤ). Consequently no hyperplane contains n dictionary columns, counting their indices. Every n columns are independent, as is every smaller collection. This is the equality case of the elementary information-set bound for a linear code.

Fix b and put W={λ : λ(e_b)=0}. Choose λ₀ in W which is nonzero on each dictionary column outside the line F e_b. Each forbidden vanishing is a proper subspace of W, and an infinite field permits avoiding finitely many such subspaces at once. If there were no column on F e_b, the diagonal in (1) would be invertible and the n-dimensional image of its product with D_b would lie in the (r−n)-dimensional kernel of C_b. Here r−n=n−1. Hence some column lies on F e_b. Its index is unique by independence of pairs.

Remove this index and denote the remaining matrices by C′,D′. Each has rank at least n−1. The shortened diagonal X₀ from λ₀ is invertible, and C′X₀D′=0. Since the ambient dimension is now 2n−2, both ranks must be n−1 and

    X₀ im(D′) = ker(C′).

For λ in W, write Xλ for its shortened diagonal. Equation (1) shows that im(D′) is invariant under X₀⁻¹Xλ. We can choose λ₁ such that this diagonal operator has pairwise distinct entries. Indeed, modulo F e_b, no two remaining dictionary columns are proportional. Proportionality would make them and the removed column linearly dependent, contrary to independence of triples when n ≥ 3. For each pair j,l the equality λ(vⱼ)/λ₀(vⱼ)=λ(vₗ)/λ₀(vₗ) therefore cuts out a proper hyperplane of W. Avoid all of them.

An invariant subspace of a diagonal operator with distinct eigenvalues is spanned by coordinate axes: each coordinate projection is a Lagrange polynomial in that operator. Thus im(D′) is a coordinate subspace. Every diagonal maps it into itself, and X₀ fixes it as a subspace, so it is also ker(C′). It follows that C′XλD′=0 for **every** λ, including those outside W. In (1) the single removed column now has to produce a rank-n identity by itself whenever λ(e_b)=1. It contributes rank at most one. This contradiction proves r ≥ 2n.

The elimination of a first block from the [limiting-width proof](LIMIT.md) works over the base field for exact sums. Iterating it through k−2 blocks gives R_F(n,k) ≥ k(n−1)+2 for every n ≥ 3 and k ≥ 2. The margin of one term here does not establish superlinear growth.

## A six-term construction at n=3

Use the dictionary e₀,e₁,e₂,e₀+e₁,e₀+e₂,e₁+e₂. For a fixed b the diagonal output coordinate c=b recovers e_b from its singleton. Each of the other two diagonal coordinates c recovers e_b as (e_b+e_c)−e_c. The three recovery sets are disjoint. Each dictionary vector therefore contributes to just one diagonal coordinate for that b and admits the required rank-one output factor. In characteristic two the same identity uses addition. Combined with the lower bound this gives exact rank 6, versus limiting width 5. This recovery-set interpretation is also the principle behind [tomatotomata’s PIR proposal](https://github.com/open-goat/pequalnp-proofs/discussions/26249). No novelty claim is made for the six-vector dictionary. Priority for the lower bound remains unestablished.
