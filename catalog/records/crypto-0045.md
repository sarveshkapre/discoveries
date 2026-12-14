# Integer recovery from mixed quadratic measurements

Cryptography · 2026-12-13 · Proof submission

**Question.** Can both hidden integer vectors be recovered efficiently in the blockwise-random sparse-plus-dense model?

**Result.** The submission proposes polynomial-time recovery of both vectors with probability 1 − o(1) from O(n log⁶ n) observations with fresh coefficients.

**Verification.** Under review.

**Method and credit.** Sarvesh Kapre directed the investigation. OpenAI Codex developed the argument and checks. The matching estimates address the unobserved diagonal. The experimental SDP threshold remains open.

## Sources

- [Original question](<https://aicr.info/c/0045/>)
- [GitHub submission](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/314>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/97de26fe6b48be95b55592e96b590f0dbe06fe28/c/0045/pdf/proof.pdf>)
- [Source paper](<https://eprint.iacr.org/2018/1237>)
