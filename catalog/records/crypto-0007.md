# Three-way collisions without repeated queries

Time–space tradeoffs · 2026-12-15 · Partial result

**Question.** In P. Farshim’s c/0007, what memory does a program need to find a triple collision in a uniform random function on N points?

**Result.** For T fixed, distinct queries and success at least ½, the submitted Lean argument gives N² ≤ 4T³ and, when ln N ≥ 8, N² ln N ≤ 8T² ln W for width W.

**Verification.** Lean checked · PR open. The author reports Lean replay of three modules for fixed, distinct queries. The adaptive extension without repeats and the matching upper bound are written arguments. Repeated queries remain open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks.

## Sources

- [Original question](<https://aicr.info/c/0007/>)
- [GitHub PR #320](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/320>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/884dab8c3597917076b919b06df36fab20bc40b0/c/0007/pdf/proof.pdf>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/884dab8c3597917076b919b06df36fab20bc40b0/c/0007/latex/proof.tex>)
- [Lean · Layers.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/884dab8c3597917076b919b06df36fab20bc40b0/c/0007/lean/Layers.lean>)
- [Verification scope](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/884dab8c3597917076b919b06df36fab20bc40b0/c/0007/lean/MATCH.md>)
- [Lean · Proof.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/884dab8c3597917076b919b06df36fab20bc40b0/c/0007/lean/Proof.lean>)
- [Lean · Sharp.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/884dab8c3597917076b919b06df36fab20bc40b0/c/0007/lean/Sharp.lean>)
- [Earlier research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/5aa472d505fc8c6f3d920d96a83f02b46514e8af/c/0007/pdf/proof.pdf>)
- [Earlier verification scope](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/5aa472d505fc8c6f3d920d96a83f02b46514e8af/c/0007/lean/MATCH.md>)
- [Dinur, 2020](<https://eprint.iacr.org/2020/229>)
- [Guo, Nan and Yao, 2025](<https://eprint.iacr.org/2025/1550>)
