# An anonymous three-out-of-five scheme in Lean

Secret sharing · 2026-11-29 · Formalization

**Question.** Can any three participants recover a bit anonymously while every pair learns nothing?

**Result.** Formalizes a 24-bit-share construction. Con, Li and Mazor previously solved existence with six-bit shares for five participants.

**Verification.** Under review.

**Method and credit.** Sarvesh Kapre directed the work. OpenAI Codex developed this construction and its formalization.

## Sources

- [Original question](<https://aicr.info/c/0076/>)
- [GitHub submission](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/261>)
- [Source paper](<https://eprint.iacr.org/2025/1984>)
- [Cited theorem](<https://eprint.iacr.org/2026/2145>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d8520e81ee6fd6486fcf7dab570af8ae55dab07b/c/0076/pdf/proof.pdf>)
- [Lean artifact](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d8520e81ee6fd6486fcf7dab570af8ae55dab07b/c/0076/lean/PerfectAnonymous.lean>)
