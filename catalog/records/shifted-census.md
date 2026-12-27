# Recovering a shifted Young diagram from its rank census

Algebraic combinatorics · 2026-12-26 · Research result

**Question.** Can the numbers of ways to add successive boxes recover a shifted Young diagram of unknown size?

**Result.** The counts determine the strict partition. For the unlabelled extension tree, depth 5M suffices when the largest part is at most M.

**Verification.** Both reconstruction theorems and the depth examples checked in Lean, with a separate written growth estimate. Author preprint. Candidate solution to the shape interpretation of the second assertion of Worley Problem 2. The same project answers both depth questions of Walker and Ahmed, Remark 7.1. Credit for tree rigidity belongs to the earlier papers. Two fillings of a fixed diagram cannot be distinguished. There is no claim here for ordinary Young tableaux.

Theorem 1 is Shift.shifted_census (ShiftMain.lean), with the full row distribution in Shift.row_census. Theorem 2 and the uniform bounds use Shift.linear_depth, Shift.sibling_bound, Shift.long_siblings, Shift.first_difference, Shift.sharp_example and Shift.every_size. Shift.three_counts is the three-rank formula. The secondary growth-rate estimate of Proposition 8 has a written proof only. See Sections 1 and 8 for the conventions, scope and earlier work. No claim of peer review or priority.

**Method and credit.** Sarvesh Kapre directed the investigation and approved the preprint. OpenAI Codex developed the arguments, wrote the Lean proofs and checks, and drafted the paper under the author’s direction.

**In this archive.** [Recovering a shifted Young diagram from its rank census](<../../solves/shifted-census/>)

## Sources

- [Worley, Problem 2](<https://arxiv.org/abs/2509.25446v3>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/shifted-census/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/shifted-census>)
- [Paper and references](<https://sarveshkapre.com/papers/shifted-census/>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.shifted-young-diagram-rank-census>)
