# Can the exact rational two-block rank be linear?

The [all-field lower bound](https://github.com/sarveshkapre/discoveries/tree/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-lower-bound/upstream) now rules out every asymptotic constant below \(3\). The [earlier shortening bound](SHORTENING.md) is retained for comparison. The [dense symmetry analysis](WALSH.md) and [two-input obstructions](PENCILS.md) narrow the translation constructions. These arguments do not settle the general linear-width question.

The unrestricted question remains open in this investigation. Extend the first input linearly from the coordinate basis to an arbitrary message vector $x$. Each term reads one fixed linear form $v_u(x)$. For each requested coordinate $b$, its two remaining factors form an $n$-by-$n$ matrix $M_{bu}$ of rank at most one. The exact problem is to achieve

$$\sum_{u=1}^r v_u(x) M_{bu}=x_b I_n$$

for every $x$ and $b$, with the same first forms for all targets. Factoring each matrix gives the converse. [Rossman, Appendix C](https://users.cs.duke.edu/~br148/riffle-rank.pdf)

## What the literature supports

- Rossman asks for this exact factorization. The upstream two-symbol tensor-power construction gives width at most $3^{\lceil\log_2 n\rceil}$. It already supplies a subquadratic bound. [Original question](https://users.cs.duke.edu/~br148/riffle-rank.pdf) · [Upstream theorem](https://github.com/open-goat/pequalnp-proofs/blob/f0ba75d581affddd034144e392d7ffaa2f87b3a2/lean/PEqualNP/Gct/L097.lean)
- Bini's conversion of a polynomial approximation into an exact algorithm by interpolation, including its application to tensor powers, predates riffle rank. Our contribution is the low-width interpolation family that respects the information available to each factor, its quantitative bound, and the formal two-block characteristic-zero theorem. The near-linear conclusion follows by applying that classical idea inside the permitted factorization. [Bini](https://link.springer.com/article/10.1007/BF02575865) · [Finite construction](INTERPOLATION.md) · [Lean theorem](https://github.com/sarveshkapre/discoveries/blob/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-interpolation/proof/PairBound.lean)
- In coding terminology the closest upstream result is tomatotomata's transfer from disjoint recovery sets. Its finite-field construction explicitly gives a proposal in fixed positive characteristic. There is no field homomorphism from a positive-characteristic field into the rationals. Fazeli, Vardy and Yaakobi study the code requirement, and Guo, Kopparty and Sudan study affine-invariant lifts. Randriambololona studies evaluation-interpolation and componentwise products for multiplication reductions. These supply established methods. I found no rational riffle factorization or ordinary linear-width construction for Rossman's problem in those papers. [Upstream proposal](https://github.com/open-goat/pequalnp-proofs/discussions/26249) · [PIR codes](https://arxiv.org/abs/1505.06241) · [Affine lifting](https://arxiv.org/abs/1208.5413) · [Multiplication reductions](https://arxiv.org/abs/1912.06627)

## A second exact construction over the rationals

The two-block exponent-one bound also has a direct proof using a sphere of integer vectors. It never evaluates a singular parameter. The geometric ingredient is Behrend's equal-norm construction. Coppersmith and Winograd previously used progression-free sets to select tensor products in matrix multiplication. Here each requested first symbol chooses its own set of second-symbol exponents. [Behrend](https://pmc.ncbi.nlm.nih.gov/articles/instance/1078964/pdf/pnas01693-0039.pdf) · [Coppersmith and Winograd](https://www.cs.umd.edu/~gasarch/TOPICS/ramsey/matrixmult.pdf)

Take the box $\{0,\ldots,s-1\}^d$ with $d\ge3$. Some squared-norm level contains at least $s^d/(d(s-1)^2+1)$ points. Choose any $n$ of these points as the symbol set $S$ whenever $n$ is at most this lower bound. For each $b\in S$, choose $n$ distinct vectors $t_b(c)$ from a single level of the functional $t\mapsto b\cdot t$ on the same box. The same counting bound guarantees enough choices.

For fixed $b$, multiply $\sum_{a\in S}x_a X^a$ by $\sum_c y_c X^{t_b(c)}$. The coefficient at $b+t_b(d')$ is exactly $x_b y_{d'}$. Indeed, a collision $a+t_b(c)=b+t_b(d')$ implies $b\cdot a=b\cdot b$. The equal squared norms of $a$ and $b$ then give $\|a-b\|^2=0$, hence $a=b$ and $c=d'$. Here the integer geometry selects coefficients and ordinary rational arithmetic computes them.

All products have degree at most $2s-2$ in each variable. Interpolate on a rational product grid of $(2s-1)^d$ nodes. At node $u$ the three riffle factors are $u^a$, $u^{t_b(c)}$, and the coefficient of $X^{b+t_b(d')}$ in the grid's cardinal polynomial for $u$. The first factor is shared across every request. This gives the full tensor, including off-diagonal zeros.

For fixed $d$, take $s=\lceil((d+1)n)^{1/(d-2)}\rceil$. The box has enough points on both levels, and the width is $O_d(n^{d/(d-2)})$. Taking $d$ arbitrarily large gives exponent one. This gives a shorter independent proof for the two-block statement. The earlier construction supplies the sharper recorded quantitative bound and already has an end-to-end Lean proof. The rational checker expands the actual grid interpolation for three instances and compares all 1,393 entries with the identity.

### Why this construction also stops short of linear width

Pad the box into the group $G=(\mathbb Z/(2s-1))^d$, of order $N=(2s-1)^d$. The relevant sums have no wraparound. More generally suppose any finite abelian group has a set $S$ of $n$ symbols and sets $T_b$ of $n$ elements such that $a+t=b+t'$ with $a\in S$, $t,t'\in T_b$ forces $a=b$ and $t=t'$. In the bipartite graph on two copies of $G$ with edges of differences in $S$, the $n$ edges $(t,b+t)$ for $t\in T_b$ form an induced matching. The matchings for distinct $b$ share no edge. Retain only these $n^2$ edges. The graph on $2N$ vertices is the union of $n$ induced matchings of size $n$.

The Ruzsa–Szemerédi induced-matching theorem forces $N/n$ to grow without bound. To see the triangle-removal formulation, add one new vertex per matching and connect it to the endpoints of that matching. Each triangle uses one matching vertex and one of its own edges. These $n^2$ triangles are edge-disjoint and there are no other triangles. If $N=O(n)$, eliminating them would require a positive fraction of all possible edges despite the triangle density tending to zero, contrary to triangle removal. This excludes constant-overhead group size for this coefficient-selection scheme. It gives no lower bound for unrestricted rank-one decoders. [Induced matchings and the Ruzsa–Szemerédi bound](https://people.math.ethz.ch/~sudakovb/induced-matchings.pdf)

## A sharp answer for a univariate evaluation dictionary

Identify the first input with the space of rational polynomials of degree less than $n$. First suppose the messages are $f(b)$ at $n$ distinct rational targets, and the dictionary consists of evaluations $f(t_u)$, allowing repeated nodes and arbitrary scalings. The decoders may use arbitrary rank-one matrices and can overlap.

**The minimum width in this model is $n\lceil n/2\rceil+\lfloor n/2\rfloor$.** The values for $n=2,3,4,5$ are 3, 7, 10, 17. The unrestricted three-symbol problem admits six terms, so the distinction is already visible at three symbols.

For a target $b$, let $m_b$ count its copies. Away from these copies, arrange the rank-one factors as columns of $C$ and rows of $D$. Let $X$ be the invertible diagonal matrix with entries $t_u-b$ on these remaining positions. The constant polynomial gives $\operatorname{rank}(CD)\ge n-m_b$. The powers $(t-b)^j$ give $CX^jD=0$ for $1\le j<n$.

Choose a subspace $W$ of dimension $\operatorname{rank}(CD)$ on which $CD$ is injective. The $n$ subspaces $X^jD(W)$ for $0\le j<n$ form a direct sum. Apply $C$ to a linear relation to kill every term except the initial one. Remove the zero initial term, divide by the invertible $X$, and repeat. Thus $r-m_b\ge n(n-m_b)$.

Let $m$ be the least target multiplicity and $s$ the number of terms at nontarget nodes. Apply the Lagrange polynomial of the least represented target. Only its $m$ copies and the $s$ outside terms can contribute to an identity matrix, so $m+s\ge n$. Consequently

$$r\ \ge\ \max\{n^2-(n-1)m,\ n+(n-1)m\}.$$

Minimizing over integer $m$ gives the claimed width. To attain it, store $\lceil n/2\rceil$ copies of every target and $\lfloor n/2\rfloor$ copies of one extra rational node. For each target, use its direct copies on separate diagonal positions. For each remaining diagonal position recover its value by interpolation from the other $n-1$ targets and the extra node, using a fresh copy of each. This constructs the full identity with permitted terms.

## The earlier superlinear bound for an arbitrary basis

The accompanying paper strengthens this estimate to n(n+1)/2, with a matching construction for even n. The argument below is an alternative elementary estimate.

More generally, the messages may be **any** basis $\lambda_1,\ldots,\lambda_n$ of the dual of the polynomial space above. The first forms still sample that polynomial at arbitrary finite rational nodes with arbitrary multiplicities. **For any positive integer $K$, width $r\le Kn$ implies $n<4K^2$.** In particular this class costs $\Omega(n^{3/2})$ even with an arbitrary change of basis and arbitrary overlapping decoders.

Assume $r\le Kn$ and $n\ge4K^2$. Call a node heavy if its multiplicity exceeds $n/(2K)$. There are $h<2K^2$ heavy nodes. Their vanishing polynomial $f$, the product of the distinct linear factors, has degree $h<n$. Some $\lambda_b(f)$ is nonzero because the messages form a dual basis. Fix this target. For $0\le j\le M=n-1-h$ write $a_j=\lambda_b(ft^j)$. Thus $M\ge2K^2$ and $a_0\ne0$.

Factor the matrices at the light positions into $C,D$, absorbing $f(t_u)$ in one side. For $T=\mathrm{diag}(t_u)$ the moment equations are $CT^jD=a_jI_n$. Form the rectangular scalar Hankel matrix $H=(a_{i+j})$ for $0\le i\le M-K$ and $0\le j\le K$. The matrix with blocks $a_{i+j}I_n$ factors as a stack of $CT^i$ times a row of $T^jD$. Its rank is $n\,\mathrm{rank}(H)\le r\le Kn$. Hence there is a nonzero polynomial $q$ of degree at most $K$ with $\lambda_b(fqp)=0$ for all $p$ of degree at most $M-K$. Since $a_0\ne0$, $q$ is nonconstant.

Delete the light positions where $q$ vanishes. Its at most $K$ distinct roots remove at most $n/2$ positions. On the remaining positions write $C',D'$ for the restrictions and $X=\mathrm{diag}(q(t_u))$. The matrix $C'D'$ has rank at least $n/2$, since deleting one position changes the rank by at most one and initially $CD=a_0I_n$. Also $C'X^jD'=0$ for $1\le j\le2K$. The deleted terms vanish at these powers, and $p=q^{j-1}$ has degree at most $(2K-1)K\le M-K$. The direct-sum argument gives $2K+1$ independent copies of dimension at least $n/2$ inside at most $Kn$ positions, a contradiction.

## A separate obstruction for disjoint recovery

Suppose the shared dictionary has $r=cn$ columns and each of the $n$ messages has $n$ pairwise disjoint sets of columns spanning it. Independently sample each column with probability $p=1/(2c)$. For a fixed target the recovery events on its chosen sets are independent. If their sizes are $s_1,\ldots,s_n$, their sum is at most $r$, so convexity gives $\sum_jp^{s_j}\ge np^c$. The probability of recovering this target is at least $1-\exp(-np^c)$. The span of the sampled columns can contain at most as many independent messages as there are sampled columns. Taking expectations yields

$$n(1-\exp(-n/(2c)^c))\le pr=n/2,\qquad (2c)^c\ge n/\log 2.$$

In this model $r=\Omega(n\log n/\log\log n)$ over any field. This is an elementary sampling consequence of the PIR recovery condition. It applies to that sufficient condition in the public proposal.

A concrete example explains why a target-by-target extension fails. Use seven nodes $t=0,\ldots,6$, and let $J$ be the 3-by-3 reversal matrix. Write $v(t)=(1,t,t^2)^T$. Take the message space of all $z\in\mathbb Q^7$ such that $\sum z_t v(t)v(t)^T$ is a scalar multiple of $J$. The five moment rows are independent by Vandermonde, so this space has dimension three. Define the requested message to be that scalar. Multiplying the matrix equation by $J$ on the right gives a seven-term decoder for three identity positions at that target. Every scalar recovery vector vanishes on the kernel of the five moments and is therefore the evaluation of a polynomial of degree at most four on the seven nodes. A nonzero one occupies at least three positions. Three disjoint recoveries would occupy at least nine. The example handles one target. It shows that the local matrix identity alone does not imply the PIR hypothesis.

## What remains in the full model

There is an exact formulation for testing dense dictionaries. Discard zero columns and choose a reference message $x_0$ with all $v_u(x_0)\ne0$ and all target coordinates nonzero. The rationals are infinite, so finitely many proper hyperplanes can be avoided. For each fixed $b$ rescale $x_0$ to have $b$-coordinate one. Form the space of diagonal matrices

$$\mathcal H_b=\{\mathrm{diag}(v_u(x)/v_u(x_0)):x_b=0\}.$$

The target $b$ has an exact decoder if and only if there is an $n$-dimensional subspace $U_b\subseteq\mathbb Q^r$ with $U_b\cap\sum_{H\in\mathcal H_b}HU_b=0$. In one direction normalize the matrices so $CD=I_n$ and take $U_b=\mathrm{im}(D)$. Every $HU_b$ lies in $\ker C$. In the other direction choose $D$ identifying $\mathbb Q^n$ with $U_b$. Define $C$ as its inverse there and zero on the interference space, then extend linearly to all of $\mathbb Q^r$. Rank-one factors are the columns of $C$ and corresponding rows of $D$, with the reference scalings undone. This imposes a common dictionary and allows different subspaces at different targets.

The remaining construction problem is to satisfy this condition for all $n$ independent targets in $Cn$ positions, with $C$ independent of $n$. A rational dictionary whose symmetry acts transitively on the target coordinates could reduce the simultaneous checks to one. The one-target example alone provides no such symmetry.

## Verification

The sharp restricted optimum and preliminary changed-basis bound have written proofs. [ExactDictionary.lean](ExactDictionary.lean) verifies the independence step for any injective linear shift and the sphere collision lemma over the rationals. The characteristic-zero exponent theorem and both new lemmas were replayed with Lean 4.36.0 and the Lean kernel checker using only the standard axioms listed in the replay log. [Current dictionary lemmas](replay.txt) · [Earlier characteristic-zero package](https://github.com/sarveshkapre/discoveries/tree/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-interpolation)

The rational checker expands the sharp construction for $2\le n\le8$, checks every tensor entry, and compares the widths against the independent integer minimization. It also tests every entry of the one-target example and checks all 127 nonempty subsets to compute its maximum number of disjoint recoveries. Run python3 -I check_dictionaries.py. [Exact rational verifier](check_dictionaries.py)
