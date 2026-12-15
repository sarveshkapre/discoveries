# A three-point obstruction to the degree-ten polynomial method

Number theory · 2026-12-13 · Formal proof

**Question.** Can a symmetric homogeneous polynomial of degree ten that is odd in each variable produce a nonzero multiple of a⁵b⁵ by the same six-term map?

**Result.** No. A linear combination of evaluations at (1,1), (1,2) and (1,3) vanishes on every such image and gives 336000 on the target monomial.

**Verification.** Lean checked over integers. The obstruction applies only to this family of polynomials. It does not decide the underlying divisibility question.

**Method and credit.** Huard, Ou, Spearman and Williams supply the divisor identity. Rishi Bajaj isolated the reduced-logarithm condition. Lien-Hung Su proved more general Euler-product congruences and Hennyrick supplied a Lean proof for A023871. Sarvesh Kapre directed the investigation. OpenAI Codex developed the alternate calculation and helped with the obstruction, Lean proofs, computations and writing.

**In this archive.** [A divisor convolution for squares of reduced Euler logarithms](<../../solves/cubic-euler-comparisons/>)

## Sources

- [Original question](<https://oeis.org/A023871>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/9b1ad3b3a3abd824ba40c6241f3ea2b1b3aeefcc/solves/cubic-euler-comparisons/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/df64222aeef8b3ac95a1e6ee547f3582fc339426/solves/cubic-euler-comparisons>)
- [Divisor convolution, Theorem 1](<https://people.math.carleton.ca/~williams/papers/pdf/249.pdf>)
- [Bajaj’s reduction](<https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/EulerProductCubicCartierMoments.md>)
- [Su’s preprint](<https://doi.org/10.5281/zenodo.23696124>)
- [Hennyrick’s Lean proof](<https://github.com/lefttosolve2/open-math-agents/pull/13674>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25228263>)
