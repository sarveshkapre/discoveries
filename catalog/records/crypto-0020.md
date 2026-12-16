# A proposed counterexample for key agreement

Foundations of cryptography · 2026-12-15 · Proof submission

**Question.** How does a stateless symbol oracle affect the helpfulness question for ordinary key agreement?

**Result.** The note proposes a counterexample in which one fixed implementation works over intervals of input lengths.

**Verification.** Under review. Lean covers finite interval and counting lemmas. The security argument and the interpretation of Couteau, Farshim and Mahmoody’s definitions remain open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks.

## Sources

- [Original question](<https://aicr.info/c/0020/>)
- [GitHub PR #323](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/323>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d71afe034b5e2a25014010c9cd19facf23f0fee6/c/0020/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d71afe034b5e2a25014010c9cd19facf23f0fee6/c/0020/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d71afe034b5e2a25014010c9cd19facf23f0fee6/c/0020/latex/proof.tex>)
- [Lean · Window.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d71afe034b5e2a25014010c9cd19facf23f0fee6/c/0020/lean/Window.lean>)
- [Couteau, Farshim and Mahmoody’s definitions](<https://eprint.iacr.org/2021/016>)
