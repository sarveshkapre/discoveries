# Near-linear riffle rank of the identity

The [literature review and exact linear-size investigation](LINEAR.md) gives a second proof of the two-block characteristic-zero exponent using an integer sphere, a sharp minimum for the univariate evaluation model, and the precise unresolved condition on unrestricted dictionaries.

For every field F and every fixed number of blocks k ≥ 2, the riffle rank of the k-fold identity is n^{1+o(1)} as the alphabet size n grows. In particular this holds over the rationals. The proof gives an explicit decomposition. The finite interpolation identity for arbitrary k and the two-block exponent-one upper bound in characteristic zero have accompanying Lean proofs. The quantitative optimization, the lower bound and the descent to small fields below are written deductions.

Benjamin Rossman introduced the measure and asked for the rank of this tensor. The upstream project already proved the two-block upper bound 3^{⌈log₂ n⌉} over all fields and ruled out a nearly quadratic lower bound. Separately, tomatotomata proposed a near-linear upper bound in fixed positive characteristic, including for fixed k, using private information retrieval codes. Our construction uses univariate polynomial interpolation at shifted points. It covers characteristic zero and gives an explicit bound uniform in the number of blocks over infinite fields. Tensor powering with interpolation is a classical method in algebraic complexity. The [exact degeneration-width theorem](LIMIT.md) also gives the sharp lower bound 1+k(n−1) for representations by rational one-parameter limits. Historical priority for these results is undetermined. [Rossman, Definition 3.1 and Appendix C](https://users.cs.duke.edu/~br148/riffle-rank.pdf) · [Upstream finite bound](https://github.com/open-goat/pequalnp-proofs/blob/f0ba75d581affddd034144e392d7ffaa2f87b3a2/lean/PEqualNP/Gct/L097.lean) · [tomatotomata’s proposal](https://github.com/open-goat/pequalnp-proofs/discussions/26249) · [Bini and coauthors on approximate bilinear algorithms](https://epubs.siam.org/doi/10.1137/0209053)

## The finite bound

With blocks numbered from 0, one riffle term is a decoder B(b) times a product of k factors. Factor i sees the symbol aᵢ and the strict prefix b₀,…,bᵢ₋₁. The target is 1 when the entire strings a and b are equal and 0 otherwise. Write R_F(n,k) for the minimum number of terms.

Choose a digit alphabet of size s ≥ 2 and a length t ≥ 1 with n ≤ sᵗ. Put

    L = k(s−1)+1,    D = (s−1)k(k−1)/2,    M = tD+1.

If F has at least max(L,M+1) elements, then

    R_F(n,k) ≤ M Lᵗ.

The three sets of interpolation points below may overlap. Only distinctness within a set matters. The M outer samples must be nonzero. A consequence for infinite fields, obtained with s=n and t=1, is the simultaneous bound (k(n−1)+1)(1+(n−1)k(k−1)/2), polynomial in both n and k. For example n=2 and k=10 give width 506 against the elementary width 1,024. For two blocks and n=2²⁴ the choice s=64, t=4 gives 65,816,594,173 against the upstream upper bound of 282,429,536,481. These are bounds on the minimum.

## Proof

Choose distinct digit values v₀,…,vₛ₋₁ and their Lagrange basis polynomials Pₐ, so Pₐ(v_b)=[a=b]. For one digit in each block and a nonzero scalar e, define the prefix address Sᵢ(e)=Σ_{j<i} v_{bⱼ}eʲ. Consider the univariate polynomial

    H(X) = ∏_{i<k} P_{aᵢ}((X−Sᵢ(e))/eⁱ).

Its degree in X is at most L−1. Interpolate it at L fixed nodes xᵤ and evaluate at Sₖ(e). The resulting expression has exactly the permitted dependencies. In term u, factor i is P_{aᵢ}((xᵤ−Sᵢ(e))/eⁱ). It uses aᵢ and the strict prefix. The decoder is the u-th node basis polynomial at Sₖ(e) and uses only b.

After summing over u, the apparent poles at e=0 disappear. Indeed, evaluating H at the complete address replaces its i-th argument by the polynomial

    v_{bᵢ} + e v_{bᵢ₊₁} + ⋯ + e^{k−1−i} v_{bₖ₋₁}.

Thus the result G(e) is a polynomial of degree at most D, and G(0)=∏ᵢ[aᵢ=bᵢ]. No summand with a denominator is evaluated at zero.

Encode each of the n symbols by a distinct length-t digit string. For each digit run the construction above with the **same** e. The product of the t polynomials has degree at most tD and its constant term is the required identity. At each nonzero e the product of the inner sums expands into Lᵗ riffle terms. Group the t factors belonging to the same block into one factor. Its inputs are still only the symbol at that block and the allowed earlier symbols. Interpolation at zero from M distinct nonzero values of e now gives M Lᵗ terms. Absorb the interpolation weights into the decoder. This is an exact sum over the field.

## Field descent and asymptotics

If the base field is finite of size q, pass to its extension K of the smallest positive degree m for which qᵐ ≥ max(L,M+1). Take a base-field basis e₁=1,…,eₘ of K and let π select the first coordinate. Expand each of the k input factors in this basis. For each index tuple (j₁,…,jₖ), the input factors are their individual base-field coordinates and the base-field decoder is π(B(b)e_{j₁}⋯e_{jₖ}). These are permitted functions. Applying π to the identity preserves its entries 0 and 1, giving at most mᵏ M Lᵗ terms. This descent is applied once to the completed digit construction. Its dependence on k matters when k grows. An infinite field of any characteristic already supplies sufficient distinct nodes.

For fixed k ≥ 2, take t to be the nearest positive integer to √(ln n / ln k), and s=⌈n^{1/t}⌉. Then t ln s = ln n + O(t/n^{1/t}), L ≤ ks, and ln M ≤ ln s + O_k(ln(t+1)). For finite fields, m = O_k(ln s + ln(t+1)), uniformly in q ≥ 2. Altogether

    ln R_F(n,k) ≤ ln n + 2√(ln k · ln n) + O_k(ln ln n).

For the lower bound fix all matching block pairs except the last. Each term restricts to a rank-at-most-one matrix in the two remaining symbols. The identity matrix has rank n over every field. Hence the growth exponent is exactly one. This argument leaves room between linear size and our upper bound.

## Verification and remaining question

[PackedRiffle.lean](https://github.com/sarveshkapre/discoveries/blob/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-interpolation/proof/PackedRiffle.lean) proves the double interpolation and the explicit factorization for arbitrary digit size, digit count, block count, and any field with the stated sampling points. [PairBound.lean](https://github.com/sarveshkapre/discoveries/blob/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-interpolation/proof/PairBound.lean) constructs the two-block sum using the repository’s own definition, for every characteristic-zero field. It also proves the exponent-one upper bound in integer form: for each positive d some K works for every n ≥ 2, with a valid width r satisfying rᵈ ≤ K n^{d+1}. This formal statement quantifies over every alphabet size and does not invoke the finite experiments. The sharper square-root logarithmic overhead and the extension-field descent are written proofs.

The earlier interpolation archive uses Lean 4.36.0. Its modules are linked above. To check the finite examples in this package run

    python3 -I verify.py

[Independent finite check](verify.py) expands actual terms and compares every entry with string equality using rational arithmetic and binary extension fields. The latter explicitly expand the factors into binary coordinates. Six cases cover 737 entries, including 676 zeros. Removing the final interpolation weight changes a tested diagonal entry from 1 to 2. [Finite controls](replay.txt)

The [exact-rank obstruction](EXACT.md) proves R_F(n,2) ≥ 2n for n ≥ 3. At n=3 a six-term construction attains this lower bound over every field, while five terms suffice in a one-parameter limit. The lower bound is a written proof. Lean and its kernel checker verified the six-term upper bound.

The specific next lower-bound question is whether R_ℚ(n,2)/n is unbounded. A positive answer must distinguish exact decompositions from families whose sums converge algebraically to the identity. For each alphabet size n the single-digit two-block construction represents that limiting identity using just 2n−1 terms at nonzero parameters, before constant-term extraction. Consequently a lower bound preserved under such limits cannot by itself establish superlinear exact rank. The corresponding constructive question is whether the interpolation overhead can be removed. Either outcome would determine substantially more than another small instance.
