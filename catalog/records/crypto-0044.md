# Low-degree relations in noisy quadratic images

Pseudorandomness · 2026-12-15 · Partial result

**Question.** Must a quadratic image with a polynomial-time noise test have a low-degree identity?

**Result.** The proposed family admits a polynomial-time test but no nonzero identity through degree ⌊n²/(8m)⌋ when n ≪ m ≪ n².

**Verification.** Under review. Lean covers four lemmas. For arbitrary maps with m = ⌈n^(1+ε)⌉ and 0 < ε < 1 the proposed bound is subexponential. The general polynomial-time question stays open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks.

## Sources

- [Original question](<https://aicr.info/c/0044/>)
- [GitHub PR #325](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/325>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a9eb7468a2b1d33ce9fcd1d60c75a67513de4901/c/0044/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a9eb7468a2b1d33ce9fcd1d60c75a67513de4901/c/0044/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a9eb7468a2b1d33ce9fcd1d60c75a67513de4901/c/0044/latex/proof.tex>)
- [Lean · Prediction.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a9eb7468a2b1d33ce9fcd1d60c75a67513de4901/c/0044/lean/Prediction.lean>)
- [inverse-scale equations](<https://arxiv.org/abs/1611.04196>)
- [degree counting](<https://eprint.iacr.org/2023/119>)
- [Hypothesis 1](<https://eprint.iacr.org/2018/1237>)
- [Earlier research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/bba303d7d543752e366e2a16cd4fc3acc9eeca57/c/0044/pdf/proof.pdf>)
- [Earlier checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/bba303d7d543752e366e2a16cd4fc3acc9eeca57/c/0044/check.py>)
- [Grid bounds](<https://arxiv.org/abs/2405.10277>)
