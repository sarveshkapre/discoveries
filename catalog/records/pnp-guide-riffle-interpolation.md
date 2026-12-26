# An interpolation upper bound for rational riffle rank

Algebraic complexity · 2026-11-26 · Partial result

**Question.** How quickly must rational riffle dictionaries grow with alphabet size?

**Result.** Over every field of characteristic zero, interpolation gives O(n¹⁺ᵋ) terms for each fixed positive ε. The argument includes a Lean development. A uniform linear bound remains open.

**Verification.** Lean-verified upper bound.

**Method and credit.** Sarvesh Kapre developed the argument with assistance from OpenAI Codex. The complete interpolation upper bound checks in Lean 4.36.0. A separate sphere proof has a formal collision lemma and an exact rational check on 1,393 entries.

**In this archive.** [The two-block riffle-rank exponent in characteristic zero](<../../solves/riffle-rank-interpolation/>)

## Sources

- [Research guide](<https://sarveshkapre.com/projects/p-vs-np/the-cost-of-equality/>)
- [Interpolation construction](<https://github.com/sarveshkapre/pequalnp-proofs/blob/5321257113e55e1eeb7e022df967e53d3d17b5d0/notes/riffle-rank-characteristic-zero/README.md>)
- [Problem source](<https://github.com/open-goat/pequalnp-proofs/blob/f0ba75d581affddd034144e392d7ffaa2f87b3a2/lean/PEqualNP/Defs/RiffleRank.lean>)
- [Original problem](<https://github.com/open-goat/pequalnp-proofs/discussions/26249>)
- [Public result](<https://github.com/open-goat/pequalnp-proofs/discussions/26249#discussioncomment-19932132>)
- [Replay](<https://github.com/sarveshkapre/pequalnp-proofs/tree/5321257113e55e1eeb7e022df967e53d3d17b5d0/notes/riffle-rank-characteristic-zero>)
- [Riffle rank · supporting code v1.0.0](<https://doi.org/10.5281/zenodo.25657388>)
