# A high-success parity reduction

Cryptography · 2026-12-13 · Partial result

**Question.** Can a parity reduction preserve the centered binomial error law?

**Result.** The submitted reduction preserves the law of each ideal query and gives full success at least max(0, 3ε − 2) from three calls. The guarantee is positive only above 2/3. Arbitrary positive success remains open.

**Verification.** Under review.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the argument and checks. The finite checks do not establish the general claim. Independent review and formalization remain open.

## Sources

- [Original question](<https://aicr.info/c/0034/>)
- [GitHub submission](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/316>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/0cbf5e20f2ad84cb3a1229cf7f7d12571ffd5b97/c/0034/pdf/proof.pdf>)
- [Finite checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/0cbf5e20f2ad84cb3a1229cf7f7d12571ffd5b97/c/0034/check.py>)
- [Source paper](<https://eprint.iacr.org/2021/1352>)
