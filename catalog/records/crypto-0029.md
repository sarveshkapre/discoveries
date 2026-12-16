# A relativized comparison of one-way functions

Foundations of cryptography · 2026-12-15 · Partial result

**Question.** What does the universal condition in Definition 8 of Buxbaum and Mahmoody imply for classical and quantum one-way functions?

**Result.** The submission reformulates the condition as an existence implication and proposes an oracle separation allowing polynomial classical advice.

**Verification.** Under review. Lean checks the equivalence and finite estimates. The simulation argument is informal. The unrelativized question remains open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks.

## Sources

- [Original question](<https://aicr.info/c/0029/>)
- [GitHub PR #330](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/330>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/8de10f34489d844e46872158f61fdb984b065b7d/c/0029/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/8de10f34489d844e46872158f61fdb984b065b7d/c/0029/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/8de10f34489d844e46872158f61fdb984b065b7d/c/0029/latex/proof.tex>)
- [Lean · Likelihood.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/8de10f34489d844e46872158f61fdb984b065b7d/c/0029/lean/Likelihood.lean>)
- [Lean · Minimality.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/8de10f34489d844e46872158f61fdb984b065b7d/c/0029/lean/Minimality.lean>)
- [Buxbaum and Mahmoody, Definition 8](<https://eprint.iacr.org/2024/2095.pdf#page=11>)
