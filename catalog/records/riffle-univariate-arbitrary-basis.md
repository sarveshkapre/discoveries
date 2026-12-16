# A quadratic lower bound after every change of basis

Algebraic complexity · 2026-12-15 · Restricted lower bound

**Question.** Can an arbitrary message basis make univariate evaluation reads cheap?

**Result.** Over every field, n independent targets of output size n require at least n(n+1)/2 evaluations of binary forms of degree n−1. This is sharp over the rationals for even n and n = 1, 3.

**Verification.** Written proof and Lean. The common polynomial factor is justified in writing. The estimate strengthens the earlier order n^(3/2) estimate. The exact odd minimum for n ≥ 5 is left open here.

**Method and credit.** Benjamin Rossman posed the identity problem. The proof uses classical binary apolarity. The supplementary notes credit the disjoint recovery proposal by tomatotomata, the interpolation method of Bini and the earlier proofs for unrestricted reads. Sarvesh Kapre used OpenAI Codex to develop the arguments, implement the checks, prepare the Lean proofs and write the paper.

**In this archive.** [A quadratic lower bound for polynomial reads in two-block riffle rank](<../../solves/riffle-width-restrictions/>)

## Sources

- [Rossman, Appendix C](<https://users.cs.duke.edu/~br148/riffle-rank.pdf>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/e01e72a2aaa70f3d2efdff09a69eacda68ebcbc5/solves/riffle-width-restrictions/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/b757cc72878498d25dacdee6566ac47742571c5e/solves/riffle-width-restrictions>)
- [Binary apolarity, Section 2.5.3](<https://arxiv.org/abs/1810.07679>)
- [Disjoint recoveries](<https://github.com/open-goat/pequalnp-proofs/discussions/26249>)
- [Earlier interpolation result](<https://github.com/sarveshkapre/discoveries/tree/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-interpolation>)
- [Separate all-field lower bound](<https://github.com/sarveshkapre/discoveries/tree/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-lower-bound>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269009>)
