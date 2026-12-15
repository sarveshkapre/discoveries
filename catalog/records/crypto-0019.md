# Stateless oracles and black-box hashing

Foundations of cryptography · 2026-12-15 · Proof submission

**Question.** Can a one-way function help only the proof of security for collision-resistant hashing?

**Result.** The submission proposes a witness for fully black-box helpfulness using a stateless symbol oracle.

**Verification.** Under review. Lean checks a certificate lemma. The oracle interface and the application of Theorem 4.12 of Couteau, Farshim and Mahmoody await independent review.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks.

## Sources

- [Original question](<https://aicr.info/c/0019/>)
- [GitHub PR #323](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/323>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d71afe034b5e2a25014010c9cd19facf23f0fee6/c/0019/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d71afe034b5e2a25014010c9cd19facf23f0fee6/c/0019/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d71afe034b5e2a25014010c9cd19facf23f0fee6/c/0019/latex/proof.tex>)
- [Lean · Certificate.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d71afe034b5e2a25014010c9cd19facf23f0fee6/c/0019/lean/Certificate.lean>)
- [Couteau, Farshim and Mahmoody’s definitions](<https://eprint.iacr.org/2021/016>)
