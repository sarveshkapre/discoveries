# Odd cycles from a few fixed differences

Graph theory · 2026-12-15 · Cyclic colorings

**Question.** Do constant colors at a few distances force an odd cycle?

**Result.** For odd L ≥ 2^k + 1, the Toeplitz threshold is 2^(k − 1)(L − 1) + 1. The upper bound requires only the k + 1 power-of-two differences to be constant.

**Verification.** Proof and computation. The earlier report gives the case of three colors and length nine. The Lean certificate verifies that case even with the other differences arbitrary. A separate replay confirms the cyclic order-33 exclusion.

**Method and credit.** The Erdős Problem a Day report gives the four-difference certificate at length nine. The interval argument generalizes that construction. Jenssen and Skokan treat sufficiently long odd cycles. Huang, Lu, Yang and Chen study unrestricted multiplicities in two colors. Sarvesh Kapre is the author. OpenAI Codex assisted with the arguments, formalization, verification code, literature checks and writing.

**In this archive.** [Odd cycles through one more vertex in a recursive coloring](<../../solves/erdos556-nine-cycle/>)

## Sources

- [Erdős problem 556](<https://www.erdosproblems.com/556>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/acb98a2a8298568db583580d2902436d9c69d8d3/solves/erdos556-nine-cycle/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/d105e4ce35efa219195614c2d6af785ff474bbf5/solves/erdos556-nine-cycle>)
- [Earlier four-difference argument](<https://erdosproblemaday.com/report/556>)
- [Jenssen and Skokan](<https://arxiv.org/abs/1608.05705>)
- [Huang, Lu, Yang and Chen](<https://arxiv.org/abs/2609.07285>)
- [Small Ramsey Numbers](<https://www.combinatorics.org/ojs/index.php/eljc/article/viewFile/DS1/pdf>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268396>)
