# A leading-constant refinement for the trifferent-code upper bound

Sarvesh Kapre · 4 December 2026 · notes updated 15 December 2026

[Girardi, Della Fiore, Lami and Dalai](https://arxiv.org/abs/2612.20309) have since proved an exponential upper base strictly below 3/2. The normalized limsup studied here therefore vanishes. The purpose of this note is the exact finite inequality and an optimal coefficient within a particular relaxation.

## Result and status

Let T(n) be the largest size of a ternary trifferent code of length n. Building on the universal combinatorial lemmas in Section 3 of Bhandari and Khetan, *Constructions and Upper Bounds for Trifferent Codes*, arXiv:2611.33212v1, the argument below gives

\[
 T(n)\leq\left(\sqrt{\frac{640}{19}}+o(1)\right)
             \frac{(3/2)^n}{\sqrt n},
 \qquad \sqrt{640/19}=5.803810000880093\ldots.
\]

The paper explicitly states the leading constant 8+o(1). This refines that constant by about 27.45%, while retaining the exponential base 3/2 and the polynomial power n^(-1/2). It is not an improvement in either of those exponents, and it does not solve the asymptotic trifferent-code problem.

The new finite arithmetic inequality is kernel-checked in `UpperConstant.lean` under Lean 4.36.0. The original universal geometric lemmas, the projection collision argument, and the asymptotic limit are not formalized in that file. See the indicated sections of the cited paper for the geometric lemmas.

### Source material

- https://arxiv.org/abs/2611.33212v1
- https://arxiv.org/html/2611.33212v1#S3
- https://arxiv.org/pdf/2611.33212v1 (pages 24–33)

## 1. The existing combinatorial input

Fix a trifferent code C⊆{0,1,2}^n with |C|=M. A mask q determines the binary box consisting of words differing from q in every coordinate. Each such box contains at most two codewords. Let Z be the number of empty boxes (holes), and D the number of boxes with two codewords.

At a hole q let d_q be the number of directions with a pair of contacts, in the paper's terminology. Let I(q) be the number of isolated triples in the graph Γ_q. Let H count the six-word completed objects, and H_0 count those isolated in the global object graph Ω. Define

\[
 A=\sum_{q\text{ a hole}}d_q.
\]

The source proves the exact identities

\[
 \sum_q\binom{d_q}{3}=3H, \tag{S28}
\]

\[
 \sum_q I(q)=2H+H_0. \tag{S34}
\]

The second identity uses the source's coherence lemma, Lemma 3.2. All edges incident to a completed object have the same central hole. This is the principal nontrivial geometric premise inherited from the paper. It is not inferred here from finite examples.

Section 3.5 additionally proves

\[
 I(q)\leq
 \begin{cases}
 0&d_q\leq2,\\
 1&d_q=3,\\
 4&d_q=4,\\
 \lfloor d_q/3\rfloor&d_q\geq5.
 \end{cases} \tag{L}
\]

For d≥5 the reason is that the isolated triples are pairwise disjoint. The paper records this stronger bound, but then uses only I(q)≤d_q in its final calculation.

The pair-count identity in source Equation (36) is

\[
 A=\frac12\sum_{\{x,y\}\subseteq C}(n-d(x,y))2^{n-d(x,y)}. \tag{P}
\]

All sums over pairs in this note are over unordered pairs of distinct codewords.

## 2. An exact improvement of the hole charge

For every nonnegative integer d and every nonnegative integer i satisfying (L),

\[
 19d+3i\leq80+2\binom d3. \tag{1}
\]

For d=0,1,2 the assertion is immediate. For d=3,4,5 the maximal allowed i values are 1,4,1, and substitution proves (1). Equality occurs at (d,i)=(4,4).

For d≥6, 3i≤d. Moreover

\[
 2\binom d3-(20d-80)
 =\frac{(d-6)(d-5)(d+8)}3\geq0.
\]

This proves (1); equality also occurs at (d,i)=(6,2). The Lean proof establishes the same fact by Pascal recurrence and induction, without a polynomial tactic or a finite extrapolation.

Summing (1) and substituting (S28) and (S34) gives

\[
 19A+3(2H+H_0)\leq80Z+6H,
\]

hence the stronger exact charge

\[
 \boxed{19A+3H_0\leq80Z.} \tag{2}
\]

In particular

\[
 A\leq\frac{80}{19}Z\leq\frac{80}{19}3^n. \tag{3}
\]

This replaces the source's A≤16Z/3.

### Sharpness for these abstract constraints

Take 17 formal holes with (d,i)=(4,4) and two with (d,i)=(6,2). Their totals are

\[
 Z=19,\quad A=80,\quad\sum i=72,\quad\sum\binom d3=108.
\]

They satisfy both exact representation equations with H=36 and H_0=0, and achieve equality in (2). Therefore the coefficient 80/19 cannot be improved from only the local caps and these two moment identities.

**These aggregate values need not be realizable by a trifferent code.** This example identifies a limitation of this particular inequality argument. A stronger charge would need additional structural information.

## 3. Count A directly through projections

For I⊆[n], let P_I be the number of unordered pairs of codewords agreeing on all coordinates in I. If a pair agrees in k coordinates, then

\[
 \sum_{I\subseteq\text{its agreement set}}|I|=k2^{k-1}
\]

(with value zero when k=0). Identity (P) therefore gives the exact equality

\[
 \boxed{A=\sum_{I\subseteq[n]}|I|P_I.} \tag{4}
\]

If |I|=k, let m_u count the words with projection u∈{0,1,2}^I. Then

\[
 2P_I=\sum_u m_u^2-M
       \geq\frac{M^2}{3^k}-M, \tag{5}
\]

by Cauchy–Schwarz applied to the 3^k nonnegative multiplicities whose sum is M. Also P_I≥0.

For any integer K with 0≤K≤n, sum (5), with weight |I|, only over |I|≤K and discard the remaining nonnegative terms. The result is

\[
 2A\geq M^2\sum_{k=0}^K k\binom nk3^{-k}
       -M\sum_{k=0}^K k\binom nk. \tag{6}
\]

Combining with (2) yields the exact, finite-n inequality

\[
 \boxed{
 19\left[M^2\sum_{k=0}^K k\binom nk3^{-k}
       -M\sum_{k=0}^K k\binom nk\right]+6H_0\leq160Z.
 } \tag{7}
\]

This avoids the source's weighted-distance estimate, which loses a further factor in the leading constant.

## 4. An explicit normalized finite-n bound

For n≥3 choose K=⌊n/3⌋ and put

\[
 \mu=M(2/3)^n,
\]

\[
 \alpha_n=\Pr[\operatorname{Bin}(n-1,1/4)\leq K-1],
 \qquad
 \beta_n=\Pr[\operatorname{Bin}(n-1,1/2)\leq K-1].
\]

The elementary weighted binomial identities are

\[
 \sum_{k=0}^K k\binom nk3^{-k}
  =\frac n4(4/3)^n\alpha_n,
 \qquad
 \sum_{k=0}^K k\binom nk
  =n2^{n-1}\beta_n.
\]

Thus (6) becomes

\[
 A\geq\frac{n3^n}{8}
         \left(\alpha_n\mu^2-2\beta_n\mu\right).
\]

Using (2) and then Z≤3^n gives

\[
 \boxed{
 \alpha_n\mu^2-2\beta_n\mu
 \leq\frac{640Z-24H_0}{19n3^n}
 \leq\frac{640}{19n}.
 } \tag{8}
\]

Here α_n>0. Solving the quadratic gives the explicit bound

\[
 \boxed{
 M\leq(3/2)^n\,
 \frac{\beta_n+
       \sqrt{\beta_n^2+\frac{640\alpha_n}{19n}}}{\alpha_n}.
 } \tag{9}
\]

Every quantity in (7) and the probabilities in (8) can be evaluated exactly as a rational number. The square root in (9) can be bounded by an exact integer comparison if a numeric finite-n certificate is wanted.

## 5. The asymptotic constant

The cutoff K≈n/3 is linearly above the mean (n−1)/4 and linearly below the mean (n−1)/2. Chebyshev's inequality alone gives

\[
 \alpha_n=1-O(1/n),\qquad \beta_n=O(1/n)=o(n^{-1/2}).
\]

For example, for n≥18 the upper-tail threshold in α differs from its mean by at least n/24; the lower-tail threshold in β differs from its mean by at least n/6. Their variances are 3(n−1)/16 and (n−1)/4, respectively. These give 1−α≤108/n and β≤9/n. No delicate tail theorem is required.

Multiply (9) by sqrt(n)(2/3)^n and take limsup to conclude

\[
 \limsup_{n\to\infty}\sqrt n\,(2/3)^n T(n)
 \leq\sqrt{640/19}.
\]

The argument applies to all code sizes. It does not require a growing-code-size assumption or the M≥4 restriction used in the paper's intermediate distance inequality.

## 6. Verification performed

`UpperConstant.lean` passed Lean 4.36.0 and a separate kernel replay.

The Lean results cover all natural inputs.

- the local inequality (1).
- its list-sum version.
- (2) conditional on the exact geometric counting identities and local caps.
- the weaker 19A≤80Z.
- the abstract equality certificate with 19 formal holes.

`audit_upper.py` is a separate standard-library Python implementation that imports no original supplementary program. It performs these checks.

- Enumerates every skew sign matrix for dimensions 3,4,5,6 (33,864 matrices total), checking the isolated-triple caps and the local charge.
- Constructs objects from holes for five exact trifferent examples, independently checking the representation identities, coherence, pair counts, and strengthened charge.
- Evaluates the direct weighted-projection identity and the collision lower bound for every subset and every cutoff of those examples.
- Checks the abstract moment equality certificate.

The saved output is [audit_upper.json](audit_upper.json). The checks cover the listed finite examples. The argument for all lengths still uses the cited coherence theorem and local counting identities.
