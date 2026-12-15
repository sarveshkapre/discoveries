# Eightfold roots with five input exponents and eleven expanded powers

**Finiteness theorem.** Translate the shared input exponent to zero and scale one incident gap to one. Write the three support pairs as $(0,1),(0,r),(a,b)$. Among the diagrams with eleven distinct expanded powers, only finitely many complex triples $(r,a,b)$ satisfy the three necessary resultant equations below. In particular, only finitely many normalized rational exponent shapes can give an eightfold positive root of a nonzero sum of three real binomial cubes. The coarse upper bound on the number of ordered candidate shapes is 156,584. This counts possible shapes, including extraneous roots of the elimination.

**Existence remains open.** We have neither recovered a rational witness nor proved that the finite set contains none. The previous work excluded five-input cases with fewer expanded powers and gave a necessary-and-sufficient cubic test for each individual eleven-power support. NathanNT posed the broader sparse-root question. [Previous five-input results and fixed-support test](../five/README.md) · [NathanNT’s manuscript](https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex#L677)

**Original rational lower bound.** In lowest terms the ratio of the two signed connected gaps must have height at least **10,001**. Here height is the larger of the absolute numerator and positive denominator. After choosing integer exponents by primitive normalization, the full input span must therefore also be at least **10,001**. This bound permits either isolated endpoint to be arbitrarily far from the shared exponent.

The [December extension](../../CREDITS.md) uses both prime tables together to raise this lower bound to **1,000,001**. The original, disjoint checks below are retained.

## From four equations to three hypersurfaces

At a positive root, absorb the value of each input monomial into its coefficient and put $x=\rho e^t$. The first eight derivatives vanish exactly when the cubed coefficients annihilate the moments of degrees zero through seven. Let $K=(0,1,2,3,r,2r,3r)$, $T_j=(3-j)a+jb$, and $c_j=\binom3j z^j$ for $0\le j\le 3$. The isolated arm has genuine nonzero endpoints, so its first cubed coefficient may be normalized to one.

For $k\in K$, put $D_k=\prod_{s\in K,\ s\ne k}(k-s)$. Lagrange interpolation on the seven connected nodes uniquely determines their aggregate weights from the first seven moments,

    h(k) = −Σⱼ cⱼ ∏ₛ≠ₖ(Tⱼ−s) / Dₖ.

The eighth moment is equivalent to the cubic $F(z)=\sum_j c_j\prod_{s\in K}(T_j-s)=0$. Three further equations express the two private cube identities and their shared coefficient,

    h(2)²  = 3 h(1) h(3)
    h(2r)² = 3 h(r) h(3r)
    3 h(0) h(2) h(2r) = h(1)² h(2r) + h(r)² h(2).

Eliminate $z$ between the cubic and each identity separately. Clear the displayed denominators, take polynomial resultants, divide out factors corresponding to equality of two required distinct expanded powers, and make integer coefficients primitive. Restoring the first connected gap as a homogeneous variable gives degrees **46, 46 and 74**. The first two polynomials exchange under swapping connected gaps. All three are symmetric in the isolated endpoints. Separate resultants may use different roots of the cubic. Every actual witness lies among their common zeros. [Equation construction](eliminants.gp)

## Finitely many isolated endpoint pairs at every eligible ratio

Use the input midpoint $M=(a+b)/2$ and squared half-width $w=((b-a)/2)^2$. The first two equations have weighted degree at most 40 in these coordinates with weights one and two. Their coefficients of $w^{20}$ depend only on $r$ and are relatively prime. Thus, for any fixed $r$, no whole line of widths above one center satisfies both equations.

Take their resultant in $w$ at midpoint 7 and again at midpoint 11. Both degree-940 polynomials in $r$ have their full prescribed Sylvester matrix sizes. The squarefree part of their gcd has precisely the seven roots $1/3,1/2,2/3,1,3/2,2,3$. Each already repeats a node of $K$. For every eligible complex $r$, at least one section therefore has a nonzero resultant. The resultant as a polynomial in the center cannot vanish identically. It gives finitely many centers, each admitting finitely many widths. [Exact section certificates](fibers.py)

## Why the ratio itself cannot vary along a curve

Suppose there is an irreducible curve of genuine solutions. Its ratio must vary by the preceding calculation. Compactify its isolated endpoint plane to a projective plane over the ratio line. The closure must meet the fiber above $r=11/7$, since a dominant proper projection contains that point. A local parameter on the normalization of the curve describes how the endpoints approach this fiber. The same argument applies to a curve cut from a higher-dimensional component.

**Finite endpoints.** In the exact fiber at $11/7$, use the expanded midpoint $m=3M$ and $w$ as above. Two center projections using all three equations have degrees 760 and 1,178. Their gcd splits after squarefree reduction, and substitution into all three equations leaves 18 unordered endpoint pairs. Every pair has two isolated expanded positions equal to connected nodes. Continuing those two linear equalities gives explicit affine functions $a_0(r), b_0(r)$. They describe a moving collision.

Write $X=a-a_0(r), Y=b-b_0(r)$. For each polynomial the replay finds intercepts $I,J>0$, verifies that every coefficient strictly below $i/I+j/J=1$ is **identically zero over the rational function field**, and checks that the coefficients of $X^I,Y^J$ stay nonzero at the anchor. If just one of $X,Y$ vanishes identically on a branch, the other axis term rules it out. Otherwise the two axis terms force $I\operatorname{ord}X=J\operatorname{ord}Y$. The lowest-order terms on the edge must then have a common nonzero leading direction. A weighted rescaling sets the leading value of $X$ to one over the algebraic closure. The resulting three univariate edge polynomials have no common root at any of the 18 pairs. The moving collision itself has fewer than eleven powers. [Exact fiber and edge checks](finite_locus.gp)

**Unbounded endpoints.** In the projective chart $[a:b:s]$ take $b=1$, where $s=0$ is infinity. For the two private equations write $A_{40}(a)+sA_{39}(a)+s^2A_{38}(a)+\cdots$, with coefficients depending on $r$. Their degree-40 layers share a fixed squared factor $L(a)^2$, with $L$ squarefree of degree 19. Both next layers are divisible by $L$, identically in $r$. The reflected chart supplies the twentieth direction. At a root $\alpha$ of $L$, the quadratic lowest-order condition in angular displacement divided by $s$ is

    A₄₀″(α) λ²/2 + A₃₉′(α) λ + A₃₈(α) = 0.

The resultant of these two quadratics is coprime to $L$ at the anchor, as is the first quadratic’s leading coefficient. This rules out every approach from finite endpoints, including unbounded angular displacement relative to $s$. It deals with the points that an affine resultant alone can miss. [Infinity calculation](infinity.gp)

Both possible locations of a limiting point have now been exhausted. The noncollision locus is zero-dimensional, hence finite. In projective support coordinates the isolated-point Bézout bound is $46\cdot46\cdot74=156{,}584$. It is an upper bound before testing the common coefficient ratio, reality and rationality.

## Independent checks

A second certificate uses the residue $r=13/11=7279\pmod{10007}$ and eliminates the center first. Even over the algebraic closure of the residue field, the width projection and substitution leave 18 collision pairs. For each pair the exact vanishing of all coefficients below its edge holds in characteristic zero and the required edge coefficients and coprimality survive reduction. The same verification holds at infinity, with squarefree angular roots lifting in algebraic extensions. The valuation argument rules out a lift with eleven distinct powers for every rational $r\equiv7279\pmod{10007}$ with denominator prime to 10,007. It works for algebraic isolated endpoints as well. A dominant complex curve defined by these algebraic equations would give algebraic endpoints above all but finitely many rational ratios. This independently contradicts dominance. Both certificates use the same three necessary hypersurfaces. [Residue-fiber certificate](residue_lift.gp)

For a separate derivation with no global coefficient tables, use the quadratic kernel on all eleven nodes to recover the connected-arm weights. This time the first three isolated coefficients interpolate the numerator of the moment kernel, and the fourth gives the cubic. Project onto squared half-width first. This reproduced the rational exclusions from the connected-node interpolation for every eligible ratio of height at most ten. [Quadratic-kernel verifier](quadratic.gp) · [Center-first verifier](slices.gp) · [Receipts](verification.txt)

## Rational height certificate

For each of two disjoint groups of primes, enumerate every affine residue of the three global equations at each ratio residue. The angular resultants exclude points at infinity. At the finite points, specialize the exact edge polynomials of the moving collision pairs. When every residue solution lies at a covered pair with nonzero edge intercepts and coprime lowest terms, the comparison of valuations rules out any genuine rational lift of that entire ratio class. For this height test only residue-field points are needed, since the support coordinates are rational. A class whose checks are inconclusive receives no credit. A prime dividing the denominator of the normalized ratio is skipped. [Residue certificates](sieve.gp)

Swap the connected gaps to arrange the ratio as $n/q$ with $1\le q\le |n|$. Among the **60,794,972** signed reduced ratios with $|n|\le10{,}000$, each prime group separately leaves the same 15. Four repeat a connected expanded power. The eleven eligible exceptions are $-1,-2,-3,-3/2,4,5,6,5/2,4/3,5/3,6/5$. Both fixed-ratio eliminations above exclude them. The first residue pass uses 24 primes from 191 to 317. The second uses 20 different primes from 331 to 443, specializes coefficients by Horner evaluation and reverses the order of the isolated inputs. A Stern–Brocot traversal independently counts and covers the ratios without a gcd enumeration. [Field tables and census](height.py) · [Independent rational enumeration](verify_height.cpp)

## Genuine algebraic points

The four original equations have nondegenerate solutions over the algebraic closure of the rationals. For example, modulo 193 the coordinates $(r,a,b,z)=(76,78,117,98)$ give five input exponents, eleven expanded powers, nonzero private weights and eight zero moments. In the quadratic-kernel and connected-node formulations, the Jacobian determinants at this point are respectively 29 and 75 modulo 193. Multivariate Hensel lifting gives an exact solution over the 193-adic numbers. The finite support locus and the nonzero cubic make these coordinates algebraic over the rationals. Embedding their number field into the complex numbers and recovering the cube coefficients gives an order-at-least-eight solution with algebraic complex data. The two other prime checks give the same existence conclusion. Rational support and a real embedding with the required coefficients remain open. [Eight moments, two Jacobians and lifts through 64 prime powers](smooth.gp)

## Replay

Use Python 3 and PARI/GP. From this directory run the following commands. The global calculation generates its integer polynomials from the displayed moment equations. A saved directory can be reused to inspect the certificates.

    python3 -B replay.py --save eleven-replay
    python3 -B slice_scan.py 10
    python3 -B slice_scan.py 10 --independent
    python3 -B slice_scan.py 5 --complex

For the height checks use Python with NumPy and a C++17 compiler. The two groups regenerate their residue tables from the saved global polynomials.

    python3 -B height.py eleven-replay first > eleven-first.txt
    python3 -B height.py eleven-replay second > eleven-second.txt
    c++ -O3 -std=c++17 verify_height.cpp -o eleven-verify-height
    eleven-verify-height eleven-first.txt
    eleven-verify-height eleven-second.txt

The exact remaining calculation is to isolate the points of the three global equations after removing the node-collision locus, filter for rational support coordinates, and evaluate the original cubic and all three identities at a single admissible real root. The [fixed-support checker](../five/support.gp) already implements that last step. See [the replay](../../replay.txt) for the current computations.
