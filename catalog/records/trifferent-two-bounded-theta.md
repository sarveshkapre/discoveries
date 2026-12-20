# An infinite family of two-bounded trifferent codes

Coding theory · 2026-12-12 · Formalization

**Question.** Can the ordered theta construction proposed by Amarnani be made to work at every size?

**Result.** For each integer t ≥ 1 there are 10t distinct ternary words of length 4t + 2 with exactly two occurrences of 2 in each word. Every three distinct words take three distinct values in some coordinate. Padding gives at least 10⌊(n − 2)/4⌋ words of length n for every n ≥ 6.

**Verification.** Lean-checked. The Lean proofs certify both constructions. The length-ten witness gives a lower bound. Its optimality and historical priority are left open.

**Method and credit.** Source of the question or construction — N. N. Amarnani, Bounds on Trifferent Codes, Section 6.1. Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [Two certificates for trifferent codes](<../../solves/trifferent-codes/>)

## Sources

- [Original question](<https://repository.tudelft.nl/record/uuid:57a405cf-c3f2-4aa2-afd0-7c2840a9c8b6>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/trifferent-codes/paper.pdf>)
- [Lean proof and replay](<https://github.com/sarveshkapre/discoveries/tree/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/trifferent-codes>)
- [Shorter codes](<https://doi.org/10.1016/j.exco.2024.100139>)
- [Hexagon preprint](<https://hexagonmath.org/2612.02743v1>)
