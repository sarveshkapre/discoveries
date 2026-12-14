# Noisy points and quadratic images

Pseudorandomness · 2026-12-13 · Partial result

**Question.** For c/0044, can a uniform test distinguish the output of m quadratics in n variables from the same output with independent integer noise?

**Result.** The note gives a polynomial-time test for m ≥ a n² with fixed a > 0. For m = ⌈n^(1+ε)⌉ and 0 < ε < 1, its bound is subexponential and the polynomial-time question remains open.

**Verification.** Public fork · finite checks only. Checks cover all 66,048 subsets of two small grids. The general argument awaits independent review. The claim uses the coefficient and input bounds of Hypothesis 1 and the stated noise condition.

**Method and credit.** This AI-assisted note uses a weighted rank bound. It builds on Ünal’s relation counts and compares the grid bound of Golovnev and coauthors with the noisy setting of Barak, Hopkins, Jain, Kothari and Sahai.

## Sources

- [Original question](<https://aicr.info/c/0044/>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/bba303d7d543752e366e2a16cd4fc3acc9eeca57/c/0044/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/bba303d7d543752e366e2a16cd4fc3acc9eeca57/c/0044/check.py>)
- [Original hypothesis](<https://eprint.iacr.org/2018/1237>)
- [Ünal, 2023](<https://eprint.iacr.org/2023/119>)
- [Grid bounds](<https://arxiv.org/abs/2405.10277>)
