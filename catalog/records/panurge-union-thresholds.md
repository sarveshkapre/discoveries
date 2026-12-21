# Exact thresholds for common intersections in union-closed families

Combinatorics · 2026-12-20 · Formal proof

**Question.** How many members of a union-closed family of sets must have size at least k before six share k points?

**Result.** The exact answer is (k² + 5k)/2 + 6. For k = 2, twelve sets can avoid six sharing a pair, but thirteen cannot. For c = 2ᵈ + u + 1 with d ≥ 2 and 0 ≤ u < d, the least threshold equals the sum of binomial(k + d, i) over 0 ≤ i ≤ d, plus u + 1, for all sufficiently large k. For d = 2 it holds for every k ≥ 0.

**Verification.** Joint preprint with a Lean proof of the finite threshold theorem.

**Community update.** Cameron-Lyons refuted the formal claim that for every c ≥ 1 a single polynomial works at every k. The joint results cover c = 6 and specified families for sufficiently large k. Review of the statement and novelty is pending. [Left to Solve](<https://lefttosolve.com/p/mo-233319>) · [Formal refutation](<https://lefttosolve.com/r/84004#proofs/mo-233319.lean>)

**Method and credit.** Sunidhi Ashtekar and Sarvesh Kapre. A graph of missing pairs gives the bound for six. Counting extensions of faces gives the exact higher-rank result. Lean verifies minimality and sharpness for finite families. The paper treats the reduction from arbitrary ground sets in prose.

## Sources

- [Original question](<https://mathoverflow.net/questions/233319>)
- [Preprint DOI](<https://doi.org/10.5281/zenodo.25468398>)
- [Lean theorem](<https://github.com/sarveshkapre/discoveries/blob/main/collaborations/panurge-union-thresholds/README.md#verification>)
- [Kernel replay](<https://github.com/sarveshkapre/discoveries/blob/main/collaborations/panurge-union-thresholds/Verification.log>)
- [PDF](<https://github.com/sarveshkapre/discoveries/blob/main/collaborations/panurge-union-thresholds/paper.pdf>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.union-closed-common-intersection-thresholds>)
