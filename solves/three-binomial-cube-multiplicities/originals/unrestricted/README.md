# What an eightfold positive root would require

November 27, 2026. Let the nonzero polynomial P be a sum of three cubes of real polynomials with at most two terms each. Count distinct exponents in the *inputs* before cubing and ignore zero coefficients. To compute normalized span, translate the least input exponent to zero and divide the differences by their gcd. One occupied exponent has span zero.

**Any eightfold positive root requires at least five distinct input exponents and normalized span at least 66.** The five-exponent case remains open. In the six-exponent case, no five of the exponents can belong to one nine-term arithmetic progression, even if the sixth exponent is arbitrarily far away. These are necessary conditions. We found no integer-exponent example of order eight and have no general upper bound of seven. maxkieff’s example attains seven, and Aargau’s general upper bound is nine. NathanNT posed the integer question and supplied the two-cube interpolation method. [Original example](https://github.com/open-goat/pequalnp-proofs/discussions/21999) · [General bound](https://github.com/open-goat/pequalnp-proofs/pull/23576) · [NathanNT’s manuscript](https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex#L677)

| Result | Verification |
| --- | --- |
| Three binomials on at most four input exponents, arbitrary integer span | Two exact eliminations of the common-endpoint case. Two coordinate projections for the path, with different nine-node checks. A quartic identity and a sign argument cover the triangle. |
| Five of six distinct exponents in a nine-term progression, arbitrary rational location of the sixth | PARI/GP interpolates on the other two cubes. Python/SymPy solves ordinary Taylor equations. Both cover 37 templates and 555 matchings and bound the residual normalized span by 24. |
| Every support of normalized span 65 | An independent two-cube census excludes 10,825,361 translated support multisets. The second calculation uses residue rank certificates on six endpoints, aggregate elimination on overlaps and an exact common-endpoint test. |
| Five-prime survivor at normalized span 4,221,118 | All fifteen matchings of 0,1,2,3,4,4221118 pass the necessary collision tests at 11,17,19,31,41. Each is excluded by full rank at 67 and by the unbounded progression theorem. |

These are computer-assisted proofs. The public [span-64 package](https://github.com/sarveshkapre/pequalnp-proofs/tree/6623f56f248065441749a430db1da34eaeed3170/notes/sparse-cube-span-64) is the earlier result. The new exclusions have not been formalized in Lean or reviewed externally. [Current replay](../../replay.txt)

## Moment reduction

Move the positive root to 1 by rescaling x. This absorbs a positive real multiplier into each input coefficient. With x=exp(t), a root of order eight forces the sums of H(s)s^k to vanish for k from 0 to 7, where H(s) is the **combined** coefficient at expanded exponent s. Affine transformations of all input exponents with nonzero rational slope preserve multiplicity at a positive root. They multiply the polynomial by a nonvanishing power and compose it with a power map of nonzero derivative. The calculations below can use negative or rational offsets after normalization.

Let S be the distinct expanded exponents, N its cardinality and D(T) the product of T−s over S. If N≤8, the Vandermonde matrix forces the whole polynomial to vanish. With nine nodes the only possible nonzero vector, up to scaling, is H(s)=1/D′(s). With ten nodes it is H(s)=(u+vs)/D′(s) for a nonzero pair (u,v). These follow by taking the leading coefficient in Lagrange interpolation and comparing dimensions. For a single cube the four coefficients are h₀,h₁,h₂,h₃ = A³,3A²B,3AB²,B³. An exponent shared by two cubes only reveals their **sum**.

## Why four input exponents are insufficient

Represent a binomial by an edge between its input exponents. A monomial can use an existing distinct endpoint with coefficient zero. Zero input polynomials can be omitted. Two distinct edges produce at most eight expanded powers, even if one edge is repeated. Three distinct edges on at most four used vertices form a triangle, a three-edge star or a three-edge path.

**Triangle.** Translate, scale and, if necessary, reverse the exponents to 0,1,t with t≥2 by taking the shorter gap first. With nine distinct nodes, the two contributions at zero are forced by the private coefficients at 1,2 and t,2t. Thus

    3 H(0) = H(1)²/H(2) + H(t)²/H(2t).

Substituting the nine-node kernel and clearing denominators gives the necessary equation

    77 t⁴ + 95 t³ − 396 t² + 95 t + 77 = 0.

The other factors occur only at node collisions. For t≥2, the quantity 77 t² + 95 t − 396 is at least 102. Multiplying it by t² and adding 95 t + 77 gives a positive value. This argument even covers real exponents. A direct integer calculation verifies the cleared polynomial identity at 33 distinct values, enough for its degree bound of 32. [Identity check](triangle_and_crt.py)

**Star.** Move the common exponent to zero. If an offset repeats or is zero there are at most eight nodes. Otherwise scale the three offsets to 1,x,y. The nodes are zero and the three multiples b,2b,3b of each offset. With ten nodes, each arm has three private slots. Substituting the kernel into H(2b)²=3H(b)H(3b) gives a homogeneous quadratic in u,v. Write the three rows in the coordinates u²,uv,v². A solution forces their determinant to vanish. The cross product w of the first two rows must also satisfy w₂²=w₁w₃, including when the rows are dependent. The first checker eliminates y from these two conditions, removing factors confined to node collisions. Its degree-268 eliminant has rational roots only at 0, 1, 1/2, 1/3, 2, 3, 2/3 and 3/2. Every such x makes ten distinct nodes impossible.

The second checker constructs the cardinal derivatives directly and eliminates the moment parameter first for two different pairs of quadratics. Its degree-256 eliminant gives only collision ratios. Homogeneous resultants include v=0 when the leading coefficients vanish together. Clearing the content of any binary form here is valid away from collisions: the two products (u+bv)(u+3bv) and (u+2bv)² have distinct roots when b≠0, and their scalar coefficients are nonzero there.

Exactly nine nodes means two distinct offsets have ratio 2, 3 or 3/2 up to inversion. Normalize that pair to 1,h. The third arm still has three private slots. Its one-variable identity has only rational roots at which there are at most eight nodes. The independent check uses signed Vandermonde minors. [Determinant and conic](common.gp) · [Pairwise resultants and cofactors](common_independent.gp)

**Path.** Write the three pairs as (a,b),(b,c),(c,d). An outside arm reduced to one monomial leaves at most eight nodes because the other two arms meet. A middle monomial is already at one of the outside nodes. Thus a putative eightfold root on this path uses both coefficients of each arm.

With ten nodes each outside arm gives a private quadratic as in the star. At each of the two shared nodes, the contributions of the incident cubes obey one cleared cubic identity. For example at 3b, orient both incident arms away from b, label their next two slots L₁,L₂ and M₁,M₂, and write H for the aggregate coefficient there. The identity is

    3 H L₂ M₂ − L₁² M₂ − M₁² L₂ = 0.

It remains necessary when either multiplier vanishes. All four forms remain nonzero as polynomials in the moment parameter for distinct nodes: evaluation at the root of the linear form for L₂ leaves a nonzero term, and likewise for the outside quadratics. The primitives of the forms therefore lose no parameter point. Subsequent removal of node-difference factors applies only on the ten-distinct-node branch.

First set b=0,c=1 with a=x,d=y. Pairwise resultants of the two quadratics and of each quadratic with its adjacent cubic produce three conditions on x,y. Eliminate y and take a gcd. Reverse the path and reflect the exponents to obtain the same necessary list for 1−y. Of the corresponding rational pairs, 22 have ten distinct nodes. All have normalized span at most 20. A second computation sets a=0,d=1 with b=x,c=y and pairs each cubic with the **opposite** quadratic. Its different projection gives 24 candidate pairs of span at most 16.

For exactly nine nodes, any extra collision is a line in the two exponent parameters. Both charts generate all pairwise equalities and each gives 20 lines with nine generic nodes and distinct input vertices. Exceptional parameter values can only merge more nodes. In the first chart, interpolate the other two arms from a designated cube, using the remaining moment equations and the identities on private slots. In the second chart, start with H(s)=1/D′(s). Two private slots i,j of a cube determine (hₖ)^(j−i) at any slot k from the geometric progression of hₖ/binom(3,k). Eliminate the individual summands at a shared node and impose their known sum. All denominators consist of nonzero node differences and private nine-node coefficients. Both computations leave zero rational candidates with nine nodes. A separate run of the previously published two-cube checker eliminates every small-span residual from the ten-node charts. [Path computations](path.gp) · [Residual replay](residuals.py)

## An arbitrary sixth exponent

Choose the five exponents known to lie in a nine-term arithmetic progression. Translate, divide by their gcd of differences, and identify reflection. There are 37 integer templates of width 4 through 8, including templates with missing positions. The sixth exponent is now an **arbitrary rational** t. This accounts for the possibility that the five original exponents have a larger common difference than all six. For each template there are five choices for the partner of t and three pairings of the other four exponents.

Designate the cube containing t. At the m distinct expanded powers of the other two arms, the first m moment equations determine the combined coefficients from the designated cube. Enforce the remaining moment equations through order seven. Where one fixed cube has private slots, also impose its binomial-square and binomial-cube identities. Since the six endpoints are genuine, both coefficients of the designated cube are nonzero. Set one to 1 by scaling the entire sum, and remove powers of the other coefficient from the constraints before taking resultants. A possible t must be a rational root of every nonzero pair resultant. Cancellation or specialization may introduce extra roots, which are retained.

The PARI checker uses cardinal interpolation and the exponential moments. The Python checker uses ordinary Taylor coefficients binom(s,k), inverts their matrix, and fixes the opposite coefficient of the designated cube. It reconstructs necessary univariate resultants from exact integer evaluations, using the Sylvester degree bound and one extra evaluation. Across 555 matchings each checker bounds the normalized span of every remaining rational candidate by 24. The finite residual was replayed independently. [Cardinal interpolation](progression.gp) · [Taylor interpolation](progression_verify.py)

## Search beyond the previous bound

At normalized span 65 there are 634,880 primitive six-endpoint sets after translating the minimum to zero. The [existing congruence theorem](../residue-sieve/README.md) requires a collision at each of 11,17,19,31,41. Exactly 4,699 sets survive. For all 70,485 pairings a degree-three or degree-four rank certificate modulo 67 excludes all real coefficient choices. The rank conditions lift to characteristic zero by a nonzero minor. The aggregate checker handles pairwise overlaps with no shared endpoint common to all three, including all 202 cases passed to its finishing stage. The offset checker handles the 8,449 common-endpoint support multisets. Nonprimitive six-endpoint supports reduce to an earlier span.

The separate two-cube verifier enumerated **all** 10,825,361 translated triples of exponent pairs of exact span 65, including nonprimitive supports, without applying the residue sieve. It excluded every one. Both C++ programs use the public span-64 source with just the size limit raised by one in temporary build copies. [Census and both verification routes](span65.py)

As a large test forced to pass the five-prime sieve, choose 0,1,2,3,4 and t with residues 0,1,2,3,4 respectively at those primes. The least nonnegative solution is 4,221,118 modulo 4,515,863. The progression theorem covers every such lift with six distinct endpoints. A direct rank check at 67 separately excludes all fifteen matchings of the displayed representative. This single residue period is an example, not an exhaustive search of intermediate spans. [CRT and direct check](triangle_and_crt.py)

## Replay

From this directory, run the commands below. Use Python without optimization so assertions are enabled. Only the Taylor elimination needs SymPy (tested with 1.14.0). The finite censuses use a C++17 compiler and the sibling research sources. The symbolic scripts use PARI/GP 2.17.4. No network is needed.

    gp -q -f common.gp
    gp -q -f common_independent.gp
    gp -q -f path.gp
    gp -q -f progression.gp
    python3 -I progression_verify.py
    python3 -I triangle_and_crt.py
    python3 -I residuals.py
    python3 -I span65.py
