# Five distinct input exponents and an eightfold positive root

Consider a nonzero sum of three cubes of real binomials with integer exponents. Count an input exponent only if its coefficient in an active input is nonzero. Subtract the smallest input exponent and divide by the common gcd of their differences to obtain the normalized span.

**Necessary conditions.** With exactly five input exponents, a root of order at least eight requires all three inputs to have two terms. Two inputs share one exponent, and the third uses the other two. Their cubes have twelve coefficient positions. The shared exponent forces one repeated expanded power. All **eleven** remaining powers must be distinct, and the normalized span must be at least **97**. No four of the five input exponents can lie in a nine-term arithmetic progression. For each of 11, 13, 17, 19, 23, 29 and 31, at least two of the eleven expanded powers must coincide modulo that prime. Apply these congruences after primitive normalization.

No eightfold witness was found. The rational-exponent problem with eleven distinct expanded powers outside the exclusions remains open. Aargau proved an upper bound of nine for the wider problem. maxkieff's order-seven example uses six distinct input exponents. NathanNT reported the earlier span-32 computation and described two-cube interpolation. The results below extend the [related exclusions](../unrestricted/README.md). [NathanNT's question and manuscript](https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex#L677) · [Public span-64 handoff](https://github.com/open-goat/pequalnp-proofs/discussions/27603#discussioncomment-19961230)

## Why the number of expanded powers matters

At a positive root ρ substitute x = ρ exp(t), absorbing the powers of ρ into the coefficients. For the set S of distinct expanded powers and their aggregate coefficients H(s), the eight vanishing derivatives at zero are
`sum H(s) s^k = 0` for k from 0 to 7. Vandermonde forces the zero polynomial when |S| ≤ 8. For N = |S| ≥ 9, put D(u) = ∏(u−s). The kernel consists exactly of

    H(s) = Q(s)/D′(s),    deg Q ≤ N−9.

Indeed the sum of f(s)/D′(s) vanishes for every polynomial f of degree ≤ N−2 by Lagrange interpolation. Counting dimensions gives the converse. An expanded power occurring in only one genuine cube has nonzero H. Within one cube, divide its four individual coefficients by 1,3,3,1 to obtain a geometric progression. At a shared power the moment equation determines the sum of the contributions.

## Two binomials and one monomial

Counting five genuine exponents forces the two binomial supports and the monomial to be pairwise disjoint. Their nine expanded positions must all be distinct. Normalize the two four-term grids of expanded powers to j and X+jY, with j from 0 to 3. Orient both increasingly and take the narrower first, so the rational width ratio Y is at least 1. Write Z for the single remaining power. The moment kernel forces all nine weights proportional to 1/D′.

On either grid, set E(s) = (s−Z) times the product of the four differences from the opposite grid. The derivative contributions internal to the grid are a constant times (−1)^(3−j) j!(3−j)!. Thus E takes four nonzero values in geometric progression on each grid. Eliminate Z from those conditions and then eliminate X. The only rational width ratios left are 1 and 2. At ratio 1 the possible starting offsets −1, 0 and 1 overlap the grids. At ratio 2 there is no rational offset.

A second calculation centers the two grids and solves the eight moment equations by cardinal interpolation of the monomial. It imposes the cube identities directly on those eight cardinal coefficients. Its preliminary list also includes width ratio 3, which gives no rational offset on specialization. Both calculations only discard factors whose vanishing would merge required distinct powers. [Two monomial calculations](monomial.gp)

## Three genuine binomials with an extra collision

Translate the shared exponent to 0 and scale one leaf to 1. The pairs are (0,1), (0,r), (a,b) with rational parameters. Their expanded powers are

    0, 1, 2, 3, r, 2r, 3r, 3a, 2a+b, a+2b, 3b.

An additional equality is an affine plane in (r,a,b). Exact row reduction gives 28 planes with ten generic powers and 230 lines with nine, after requiring five distinct input exponents. There are no planes with nine generic powers. Three independent equalities merge at least three pairs of the eleven powers. Indeed edges giving independent equality equations cannot form a cycle, because the signed differences around a cycle sum to zero. Thus a point with nine or ten powers lies on a stratum covered by this enumeration. [Stratum generator](flats.py)

**Nine powers.** Q is constant. Evaluate a cube identity on its private coefficients or reconstruct the contributions at a shared power from private slots and require their sum to equal H. Taking rational roots on the 230 lines leaves zero candidates. The second derivation fixes the isolated pair at (0,1), intersects pairs of planes by cross products, then interpolates two cubes from the third. It also gives 230 lines and zero rational candidates. [Aggregate calculation](nodes.gp) · [Independent chart and interpolation](nine_verify.py)

**Ten powers.** Q is linear. The 28 planes fall into nine classes under exchanging the two incident arms and reversing the isolated arm. Three classes arise when a nonzero shared-arm power i equals j r, for 1 ≤ i < j ≤ 3 up to swapping arms. The other six arise when slot k in a shared arm meets slot 0 or 1 of the isolated arm up to reversal. Here k ranges from 0 to 3. Two endpoint-to-endpoint choices would repeat an input exponent and are excluded. When k=0 and the isolated slot is internal, all three arms meet at this expanded power.

For each class the derivative calculation uses both Q(s)=Z+s and Q(s)=1 up to scaling. The other moment calculation fixes two private aggregate coefficients at 1 and Z and uses the eight remaining powers as interpolation pivots. Scaling the first private coefficient to 1 is valid because the three inputs are genuine. For each pivot s, its weight is −ℓ_s(u)−Z ℓ_s(v), where ℓ_s is the cardinal polynomial of the eight pivots and u,v are the two fixed private positions. This chart includes every projective weight vector with that first private slot nonzero.

Both routes impose necessary cube identities on private slots. Two consecutive private slots determine every other slot of the same cube. At a shared position subtract these reconstructed contributions from the aggregate to recover a missing slot of another cube. Denominators at a genuine solution are nonzero private coefficients and differences of distinct powers. The checkers eliminate Z, project one exponent parameter, and recheck every rational root in the specialized family using a fresh moment calculation. A nonzero pair resultant suffices for a necessary condition. Zeros can add candidates at specializations. Factors of node differences can be removed on the stratum where the nodes are distinct. Both charts exhaust the same nine classes. [Eliminations and private-slot formulas](nodes.gp) · [Class coverage and replay](replay.py)

## Eleven powers

The kernel is quadratic. The following criterion gives a direct exact test for a single support of arbitrary size. Let the isolated grid be t₀,…,t₃. Normalize its first cubed coefficient to 1 and let z be its binomial coefficient ratio. Interpolate a quadratic Q at the first three positions from the values D′(tⱼ) binom(3,j) zʲ. Require Q(t₃)=D′(t₃) z³. This is an equation of degree at most three in z, with nonzero cubic coefficient.

On each connected arm let h₁,h₂,h₃ be the private weights Q(s)/D′(s) in slot order away from the shared exponent. Require h₂²=3h₁h₃. The remaining shared contribution is h₁²/(3h₂). The two such contributions must add to H(0). For real nonzero z and nonzero private slots, these conditions are also sufficient. Recover B as the real cube root of h₃ and A as h₂/(3B²) on each connected arm. The first eight moments then vanish and the isolated arm has a private nonzero coefficient. In particular, at rational exponents a witness would have an isolated-arm coefficient ratio of algebraic degree at most three.

Two consequences were checked in this branch.

- **Four exponents in a nine-term progression.** Translate and scale those four exponents to a primitive template and identify reflection. The fifth becomes an arbitrary rational parameter. There are 31 templates and 30 assignments of five vertices to the three pairs for each. Of the 930 assignments, 712 have eleven generic powers. The others, and specializations that merge powers, are covered by the smaller-node theorems. The quadratic-kernel test above and two-cube interpolation from the opposite coefficient normalization each leave zero rational five-exponent, eleven-power candidates. [Template checker](templates.gp)
- **A congruence obstruction.** If all eleven powers stay distinct modulo a prime, translate and scale the incident arms to (0,1),(0,r) in that field. Two different rank certificates excluded every such diagram at the seven listed primes. The first interpolates two cubes and tests homogeneous quintics. The second represents aggregate weights by a quadratic Q with three free coefficients, imposes five quadrics and a cleared shared-sum cubic, then checks that their monomial multiples span an entire homogeneous degree. A full-rank minor modulo p lifts over the rationals since all pivot-denominator differences used are nonzero modulo p. This excludes real coefficients at any integer lift. [Both residue certificates and counts](residues.py) · [Earlier rank lifting argument](../residue-sieve/README.md)

For a test that passes all seven necessary congruences, let M=955,049,953, their product. Use pairs (0,1), (0,M+2) and (2M+5,t). The first arm's expanded power 2 meets the second arm's M+2 modulo every one of the seven primes. Two eliminations exclude every rational t in the eleven-power branch. For example, taking t=3M+8 gives a primitive span of 2,865,149,867. The earlier branches cover choices of t that leave five input exponents but merge expanded powers. [Large-span test](templates.gp)

A separate search constructed 256 supports by the Chinese remainder theorem. For each support the five inputs stay distinct at every one of the seven primes, exactly one extra pair of expanded powers collides at each prime, and every four-input subset avoids the nine-term progression test. Their primitive spans ranged from 159,193,631 to 953,839,364. The exact cubic gcd excluded each support, and a fresh modular rank certificate at another prime independently checked each exclusion. These are 256 individual instances. [Sample generator and independent checks](challenge.py) · [Exact fixed-support decision procedure](support.gp)

## Independent finite census

Two programs examined 79,347,600 translated pair layouts at spans 66 through 96, retaining dilations. For span s, choose three interior vertices and one of the 30 layouts on the five vertices. Both programs reproduced 30 binom(s−1,3) **at each span**. The first enumerates a shared vertex and offsets and applies two-cube interpolation modulo 10007. The second enumerates five-vertex sets first and applies the aggregate-moment checker. Shared-coefficient elimination settled all 11,038 first-pass residuals. Monomials are included by padding one support with a zero coefficient at an existing vertex. Combined with the earlier through-65 work, this yields the lower limit of 97. [Census driver](scan.py) · [Offset enumeration](project_scan.cpp) · [Previous exact span-65 check](../unrestricted/span65.py)

## Replay locally

From this directory, with Python 3, a C++17 compiler and PARI/GP on the path, run the following commands. The unbounded proofs use exact polynomial arithmetic over the rationals. The residue and finite-range checks certify nonzero minors.

    gp -q -f monomial.gp
    python3 -B replay.py nine
    python3 -IB nine_verify.py
    python3 -B replay.py derivative
    python3 -B replay.py pivots
    python3 -B replay.py templates
    python3 -IB residues.py
    python3 -B challenge.py
    python3 -IB scan.py

To test a particular eleven-power support, pass the shared input exponent, its two leaves, and the two isolated endpoints as five integers to `python3 -B challenge.py`. It returns the number of distinct admissible real ratios and a squarefree polynomial whose real roots are precisely those ratios. A constant polynomial means there are none.

A [further calculation](../eleven/README.md) strengthens the bound 97 to 10,001 using the connected gap ratio. Combining all 44 primes increases this to 1,000,001. See [the current replay](../../replay.txt).
