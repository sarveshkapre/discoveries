# Counting failed triples by rank

Combinatorics · 2026-12-15 · Exact count

**Question.** How does one count bad triples for any uniform ternary linear map?

**Result.** Average 3^(−r(c)) over the message vectors c. Here r(c) is the rank of the columns orthogonal to c.

**Verification.** Lean kernel checked. The rank is implemented as the rank of the linear map restricted to those output positions. The translated difference count includes repetitions.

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
