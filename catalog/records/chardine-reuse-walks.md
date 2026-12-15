# Reusing witnesses in integer walks

Combinatorics · 2026-12-13 · Partial theorem

**Question.** Does the number W of witnessed rises in a unit walk always stay below or equal to its number D of descents?

**Result.** W ≤ D if each witnessed rise has a witness at distance ≤ 38 or a window requiring at most three earlier starts. A counterexample needs at least 52 steps and a prefix of height gain at least 12.

**Verification.** Lean 4.33.1 · compiler-backed checks. The archived replay covers all 48 modules under Lean 4.33.1. The development includes compiler-backed computation. No claim of peer review is made.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex assisted with the mathematical arguments, Lean code and verification.

**In this archive.** [Reusing earlier witnesses in an integer walk](<../../solves/witness-reuse/>)

## Sources

- [Lean proof and scope](<https://github.com/sarveshkapre/discoveries/blob/main/solves/witness-reuse/README.md>)
- [Original question](<https://arxiv.org/pdf/2612.03291#page=9>)
- [Earlier shallow equality result](<https://rainwangphy.github.io/aftd-platform/blog/2026-12-08-op-2872-2/>)
