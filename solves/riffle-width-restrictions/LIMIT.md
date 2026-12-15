# Exact width of a one-parameter degeneration

For any field F and positive integers n,k, the rational one-parameter degeneration width of Rossman’s k-fold identity tensor is exactly

    1 + k(n−1).

Here width means the smallest number of riffle-basic terms over F(z) whose sum is regular at z=0, entry by entry, and specializes there to the identity. Individual terms may have poles. The definition specifies a field and a rational parameter, including when F is finite. The ordinary exact rank uses coefficients in F and is at least this width. This is a written theorem. The companion Lean proofs cover the polynomial interpolation identity and ordinary upper bounds described in the [main note](INTERPOLATION.md).

## Lower bound by removing a block

Suppose a width-r family specializes to the identity. The first factor of each term is a vector in F(z)ⁿ, indexed by a₀, independent of every b. Choose min(r,n−1) such vectors. Some nonzero linear functional λ over F(z) kills all of them, since their span has dimension less than n. Select a nonzero coordinate of λ with minimum order at zero and divide every coordinate by it. All coordinates are now regular at zero and the selected coordinate, indexed by b*, is identically one. This works over every base field.

Fix b₀=b* and contract the first input by λ. The sum stays regular, so its specialization is the same contraction applied to the specialized tensor. Only a₀=b* contributes and its coefficient is one. The remaining tensor therefore specializes to the (k−1)-block identity. Every selected summand vanishes identically. Each surviving summand is a legal riffle term on the remaining blocks because b₀ is fixed. Absorb its scalar contraction into the decoder. This rules out r<n−1 immediately and gives

    r ≥ n−1 + width(n,k−1).

At k=0 the scalar 1 needs one term. Induction proves the stated lower bound. The argument also applies to ordinary exact rank by taking constant functions of z.

## Matching upper bound

When F contains at least L=1+k(n−1) elements, set s=n and t=1 in the inner interpolation of the main note. Use e=z, keeping the L terms as rational functions of z. The full sum is regular and specializes to the identity. No outer interpolation is needed.

Over a smaller field choose distinct digit labels v₀,…,vₙ₋₁ in F[z], for instance the first n powers of z. For each a put Qₐ=∏_{c≠a}(vₐ−v_c), and choose an integer M larger than the order at zero of every Qₐ. Use e=zᴹ. Choose any L distinct inner sampling nodes in F(z), which is infinite. Lagrange interpolation over F(z) works exactly as in the main note and each of the L terms obeys the input restrictions.

For block i, evaluation at the final address changes its argument from v_{bᵢ} to v_{bᵢ}+δ with δ in zᴹF[z]. The numerator of Pₐ(X)=∏_{c≠a}(X−v_c)/Qₐ belongs to F[z][X]. Its values at these two arguments differ by a multiple of zᴹ. Division by Qₐ leaves a difference regular at zero with zero constant term. Since Pₐ(v_{bᵢ}) is exactly [a=bᵢ], the full product specializes to the identity. This proves the upper bound for every F. The choice of M prevents colliding residue classes of the digit labels from corrupting the specialization.

[Exact F₂(z) check](check_limit.py) reduces the rational function for every entry in three examples. It tests 1,066 entries, with 2,730 occurrences of individual summands having poles that cancel in the sum. Removing the necessary spacing causes six of the 81 entries in the 3-symbol, 2-block test to fail.

    python3 -I check_limit.py

For two blocks the degeneration width is exactly 2n−1. A lower-bound technique valid for these one-parameter limits can therefore prove at most 2n−1 on this family. To prove that ordinary exact rank divided by n is unbounded, one must exploit an obstruction to turning the limiting family into an exact sum of comparable width. The difference between those two questions is the reason this example is worth pursuing.
