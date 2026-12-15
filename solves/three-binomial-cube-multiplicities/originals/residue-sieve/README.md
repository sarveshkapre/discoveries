# Congruence obstructions to an eightfold positive root

Consider a nonzero sum of three cubes of real binomials with nonnegative integer exponents. Write the three exponent pairs as (aᵢ,bᵢ). If the six endpoints are all distinct modulo 11, every positive root has multiplicity at most seven. Two independent exact calculations certify this for arbitrary real coefficients and unbounded exponent span. For example, the pairs (0,1), (2,3), (4,11k+5) satisfy the theorem for every nonnegative integer k. The same certificate calculation in Python also succeeds for every diagram with distinct endpoints modulo 17, 19, 31 or 41.

Each of these five primes therefore has to divide at least one pairwise difference of exponents in any order-eight example. The pair can vary with the prime. First subtract the minimum exponent and divide the six resulting exponents by their common gcd when nonzero. This preserves root order since the original polynomial is a monomial times the normalized polynomial evaluated at a positive integer power of x. Coincident integer endpoints survive this normalization. This sieve by itself gives no information for a support with an actual repeated endpoint.

NathanNT's earlier computation uses modular polynomial gcds to exclude all coefficient choices on supports of span at most 32, including repeated endpoints. The calculation here groups all integer lifts of a residue diagram and uses rank to certify characteristic-zero impossibility. [Prior computation](https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex#L519)

The [complete span-64 census](../overlap64/README.md) now covers all endpoint overlaps. The unrestricted congruence results and their proofs below still apply at larger spans.

## Why a finite calculation proves a statement about real coefficients

Rescale the positive root to 1 and absorb each real weight into the coefficients by a real cube root. Write h₀,h₁,h₂,h₃ for the coefficients of one cube in its four expanded positions. For input coefficients A,B they are (A³,3A²B,3AB²,B³). Thus every arm satisfies

    h₁² = 3 h₀ h₂,    h₂² = 3 h₁ h₃,    h₁ h₂ = 9 h₀ h₃.

The expanded exponents of arm i are tᵢⱼ=(3−j)aᵢ+jbᵢ for 0≤j≤3. Multiplicity at least eight forces eight linear equations in the twelve hᵢⱼ, one for each k=0,…,7,

    ∑ᵢⱼ tᵢⱼᵏ hᵢⱼ = 0.

These are the first eight derivatives after substituting x=exp(y). Keep separate coefficient positions when expanded exponents coincide.

1. For a prime p, take the first r equations where r is the smaller of eight and the number of distinct expanded exponents modulo p. Vandermonde gives a pivot minor of size r whose determinant is nonzero modulo p. Express the twelve coefficients as linear forms in 12−r free variables. For every integer lift the same minor is invertible over the rationals, and its determinant is coprime to p. The rational forms reduce to the computed forms modulo p. Extra equations at an integer lift may only further restrict the coefficients.
2. Substitute the forms in the nine quadratic identities. For a small degree d, multiply each quadratic by every monomial of degree d−2. If their coefficient rows span all degree-d forms modulo p, a maximal minor remains nonzero over the rationals for every lift. Thus the rows also span over the reals.
3. At a common zero, every degree-d monomial now vanishes, including every pure power of a free variable. Hence all twelve coefficients are zero, a contradiction. This argues by lifting a nonzero determinant. Merely failing to find coefficients in a finite field would not imply the theorem.

Translation and nonzero scaling of all endpoints modulo p preserve the span of the first r moment rows, by the binomial theorem. Reversing an exponent pair or reordering the three inputs permutes the coefficient positions and preserves the quadrics. With six distinct endpoints one may therefore fix the first pair at (0,1). There are 3 times C(p−2,4) remaining unordered pair diagrams.

## Exact checks

The Python checker constructs monomial coefficient matrices. The independent PARI/GP checker visits all 378 diagrams for 11 directly, computes the eight-row kernel using PARI and measures the span by evaluating degree-four forms on an interpolation grid. It reproduced full rank 126 in three diagrams, 70 in 36 diagrams, and 35 in 339 diagrams. An intentionally duplicated arm gave deficient rank in both implementations, as it must because two opposite cubes can cancel.

| Prime | Diagrams with (0,1) fixed | Certified through degree four |
| --- | ---: | ---: |
| 7 | 15 | 14 |
| 11 | 378 | 378 |
| 13 | 990 | 978 |
| 17 | 4,095 | 4,095 |
| 19 | 7,140 | 7,140 |
| 23 | 17,955 | 17,952 |
| 29 | 52,650 | 52,644 |
| 31 | 71,253 | 71,253 |
| 37 | 157,080 | 157,072 |
| 41 | 246,753 | 246,753 |

An inconclusive diagram gives no witness. Only 11 has the separate all-diagram PARI replay. The rank calculation and the lifting argument have not been formalized in Lean. [Python checker](sieve.py) · [Python results](sieve.log) · [Independent PARI checker](verify11.gp) · [Independent results](verify11.log)

Run from this directory.

    python3 -I sieve.py 7 11 13 17 19 23 29 31 37 41
    gp -q -f verify11.gp

## Six distinct integer endpoints through span 64

Translate the smallest endpoint to zero. A single prime, 41, covers every six-element set through span 40. For spans 41 through 64, 54,848 endpoint sets survived the collision requirement at all five fully covered primes. The checker enumerated each of their fifteen pairings and certified all 822,720 by a degree-three or degree-four minor at one of 67, 71, 73 or 79. Thus a polynomial witness with six *distinct* input exponents must have normalized span at least 65. This particular calculation covers six distinct endpoints. [Bounded application](span64.py) · [Result](span64.log)

    python3 -I span64.py

## A shared endpoint

The initial sieve always admits the degenerate vector obtained by cancelling two monomials at a shared endpoint. A separate certificate handles some triples where that endpoint agrees as an integer. In particular, for every k≥0, every nonzero sum of three cubes with pairs (0,1), (2,3), (0,4+11k) has positive-root multiplicity at most seven.

For the first two arms the eight expanded nodes are 0,1,2,3,6,7,8,9, distinct modulo 11. Given A,B for the third binomial, the first eight moment equations uniquely determine all eight coefficients h of the first two cubes. Specifically, let ℓₛ be the degree-seven cardinal polynomial for node s on these eight nodes, and let tⱼ be the third arm's jth expanded exponent. Then hₛ = −∑ⱼ C(3,j) A³⁻ʲ Bʲ ℓₛ(tⱼ). This is the two-arm interpolation used in NathanNT's finite census. All denominators are invertible modulo 11.

At B=0 the third arm occupies the exact shared node. Its only contribution is cancelled by the first arm at that node. All six cube identities for the two interpolated arms therefore vanish at B=0, so each is exactly divisible by B *before reducing modulo the prime*. At B≠0 divide by B and retain the resulting binary quintics. For the example, the first two quintics evaluated at (A,B)=(X,1) reduce modulo 11 to

    f = 3X⁵ + 7X⁴ + 8X² + 1
    g = 8X⁴ + 10X² = 8X²(X²−7).

Here f(0)=1 and the remainder of f modulo X²−7 is 4(X+1). Since (−1)² differs from 7 modulo 11, f and g have no common finite root even over the algebraic closure. The first quintic takes value 3 at the point at infinity (1,0). Their homogeneous resultant is therefore nonzero modulo 11 and in characteristic zero for every lift. At B=0 the whole sum uses at most eight distinct exponents, so its first eight moments cannot vanish unless it is the zero polynomial.

The [shared-endpoint checker](shared.py) applies the same division to a shared integer endpoint and otherwise distinct residues, tries either shared arm as the third arm, and tests whether quintics times quartics span all degree-nine binary forms. With the common residue at 0 and the first other endpoint at 1, it certifies 39 of 252 such diagrams at 11 and 20,439 of 27,417 at 41. These counts refer to anchored choices. The worked modulo-11 calculation above was checked independently. [Results for five primes](shared.log)

    python3 -I shared.py 11 17 19 31 41

## Three binomials sharing an exponent through span 64

There is an exact rational test requiring at most two unknowns in this family. Shift the common exponent to zero. The offsets b₁,b₂,b₃ can have either sign. The expanded exponent set S consists of zero and the nine numbers bᵢ,2bᵢ,3bᵢ. A nonzero sum with at most eight distinct nodes cannot have order eight, by Vandermonde. This also handles a zero or repeated offset.

For nine or ten nodes let D(T)=∏ₛ(T−s). Lagrange interpolation gives ∑ₛ sʲ/D′(s)=0 for j≤|S|−2. The eight moment equations are independent. At nine nodes every solution for the aggregate coefficients has h(s)=u/D′(s). At ten nodes every solution has h(s)=(u+vs)/D′(s). These formulas exhaust the kernel by its dimension. If b,2b,3b occur in just one arm, then h(2b)²=3h(b)h(3b). With nine nodes a single inequality D′(b)D′(3b)≠3D′(2b)² rules out u≠0. With ten nodes the three arms give three homogeneous quadratics in (u,v); independence of the three coefficient rows forces u=v=0.

Through normalized span 64 there were 70,406 triples of distinct nonzero integer offsets after removing common factors and choosing one simultaneous orientation. There were 11 configurations with at most eight nodes, 4,396 ruled out by the nine-node identity and 65,999 ruled out by three independent quadratics. **Every nonzero polynomial in this common-endpoint family through span 64 has order at most seven.** The calculation uses arbitrary-precision integers. The bound 64 is a computation cutoff. [Exact checker](common_endpoint.py) · [Counts](common64.log)

    python3 -I common_endpoint.py 64

For the offsets (1,4,33), an independent calculation cleared the content of each quadratic coefficient row and obtained determinant −2751439997222548220655360, which is 3 modulo 11. This verifies a representative beyond the earlier span-32 census.
