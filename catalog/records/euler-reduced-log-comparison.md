# A six-term divisor calculation for squared reduced logarithms

Number theory · 2026-12-13 · Alternate proof

**Question.** Which coefficients of the squared reduced logarithm inherit the prime powers dividing their index?

**Result.** At weights two and four the estimate holds for primes at least seven. For weight two with odd denominators it holds for primes at least five.

**Verification.** Identities checked in Lean. This argument supplies a coefficient estimate in a prior reduction. The general congruences already have proofs.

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
