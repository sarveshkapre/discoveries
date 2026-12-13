# Three-way collisions without repeated queries

Time–space tradeoffs · 2026-12-13 · Partial result

**Question.** In P. Farshim’s c/0007, how much memory does a program need to find a triple collision in a uniform random function on N points?

**Result.** For a deterministic program of width W with T fixed, distinct queries and success at least ½, Lean gives N² ≤ 4T³ and N² ln N ≤ 8T² ln W when ln N ≥ 8.

**Verification.** Public fork · restricted Lean proof. The two Lean modules cover fixed schedules. The adaptive extension without repeats and the matching construction are written arguments. Repeated queries, independent review and priority remain open.

**Method and credit.** Sarvesh Kapre directed the investigation. OpenAI Codex developed the argument and formalization. The proof counts only guesses used in the final output.

## Sources

- [Original question](<https://aicr.info/c/0007/>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/5aa472d505fc8c6f3d920d96a83f02b46514e8af/c/0007/pdf/proof.pdf>)
- [Verification scope](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/5aa472d505fc8c6f3d920d96a83f02b46514e8af/c/0007/lean/MATCH.md>)
- [Dinur, 2020](<https://eprint.iacr.org/2020/229>)
- [Guo, Nan and Yao, 2025](<https://eprint.iacr.org/2025/1550>)
