# All ternary linear blocks through rank four

Combinatorics · 2026-12-15 · Dimension bound

**Question.** Can any linear block with rank at most four beat the tetracode in independent sampling and deletion?

**Result.** No. At every length n the probability of no rainbow is at least (5/9)^(n/2) for these ranks.

**Verification.** Two exact enumerations. The enumeration covers 10,740,205 normalized subsets. Repeated words settle the longer lengths. A second counter verifies the minima in ranks three and four.

**Method and credit.** Körner and Marton used the tetracode. The sampling calculation, overlapping construction and box-counting method follow Bhandari and Khetan. Yuan and Zhu give other blocks. Sun and Ge and, separately, Girardi, Della Fiore, Lami and Dalai have since obtained stronger general asymptotic bounds. Sarvesh Kapre used OpenAI Codex to develop the arguments, formalize lemmas, implement and replay the checks, adapt the subdivision data and draft the paper.

**In this archive.** [Independent sampling from sparse ternary linear blocks](<../../solves/trifferent-asymptotic-estimates/>)

## Sources

- [Bhandari and Khetan](<https://arxiv.org/abs/2611.33212v1>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/c50f019a03698b9b76b6bfb705e166c45ed4e8c9/solves/trifferent-asymptotic-estimates/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/88e7ed70535f4c5e4044291784a97957db27a374/solves/trifferent-asymptotic-estimates>)
- [Yuan and Zhu](<https://arxiv.org/abs/2611.11262>)
- [Sun and Ge](<https://arxiv.org/abs/2612.20852>)
- [Girardi and coauthors](<https://arxiv.org/abs/2612.20309>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269413>)
