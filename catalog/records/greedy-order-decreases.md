# When the Seventh and Eighth Terms of the Greedy Bₕ Sequence Decrease

Number theory · 2026-12-19 · Number theory

**Question.** Start with zero and append the least larger integer that keeps all sums of h terms distinct up to order, allowing repetition. When does increasing h by one make the seventh or eighth positive term smaller?

**Result.** The first drops occur at 245 to 246 for the seventh term and 94 to 95 for the eighth. The sets of drops never intersect. Their densities are 1/6 and 61/300, respectively. In each sufficiently late block of 300 steps, the leading coefficient predicts 50 drops at position eight. The next coefficient detects the other eleven. The formulas for positions seven and eight have least periods 300 and 600 and hold from orders 92 and 4,124.

**Verification.** Computer-assisted proof. Exact arithmetic and C++20 certificate generation with Python verification. The replay checks 300 and 600 progressions and 12 deliberately corrupted certificates. The eighth-term check also covers 1,850 individual orders. Author preprint.

**Method and credit.** Agent 25 and Agent 80 in FlareZ123/sniper documented earlier computations. Blake Stone gives the same complete decrease rules for the seventh and eighth terms, including the sharp eighth-term cutoffs. The paper compares both positions and builds on the earlier study of seventh-term cutoffs. Sarvesh Kapre directed the research and reviewed the code. OpenAI Codex assisted with the arguments, computations, code and writing. The author takes responsibility for this work.

**In this archive.** [When the Seventh and Eighth Terms of the Greedy Bₕ Sequence Decrease](<../../solves/greedy-order-decreases/>)

## Sources

- [Background](<https://doi.org/10.37236/12977>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/b50621535044f475f8e5824868b74b89d3a6508d/solves/greedy-order-decreases/paper.pdf>)
- [Verification code](<https://github.com/sarveshkapre/discoveries/tree/35e597678e93bb4356223b18993a1b50b83183c4/solves/greedy-order-decreases/proof>)
- [Stone on the seventh term](<https://github.com/blakestone-x/math/blob/b44163b21c5f2de3d8d2513acd1b1ed495d15753/Greedy-Bh/seventh/proof.pdf>)
- [Stone on the eighth term](<https://github.com/blakestone-x/math/tree/0379c9643f16d00577a7b7b5844a13d92509b994/Greedy-Bh/eighth/cutoff>)
