# Balancing ternary words outside 21 rows

Combinatorics · 2026-12-13 · Partial theorem

**Question.** Can a single word meet Tokushige’s strict discrepancy target on every row of an ordered ternary square of size n = 3k + 1?

**Result.** For any ordered ternary square of size n = 3k + 1, one word achieves |Mᵢ(c,w) − n/3| < i for every shift c on rows 1, 2 and all rows from 24 onward. The guarantee excludes rows 3 to 23.

**Verification.** Lean 4.33.1 · formal proof. The archived replay covers all 46 modules under Lean 4.33.1. The recorded axiom reports use only standard Lean axioms. No claim of peer review is made.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex assisted with the mathematical arguments, Lean code and verification.

**In this archive.** [Balancing ternary words outside 21 rows](<../../solves/ternary-radii/>)

## Sources

- [Lean proof and scope](<https://github.com/sarveshkapre/discoveries/blob/main/solves/ternary-radii/README.md>)
- [Original question](<https://arxiv.org/pdf/2406.19945#page=7>)
