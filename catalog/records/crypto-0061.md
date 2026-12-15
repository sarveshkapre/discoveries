# A proposed log-free DDH bound

Generic group model · 2026-12-15 · Proposed bound

**Question.** How much advantage can advice and non-adaptive queries give in the fixed-coefficient DDH game?

**Result.** For prime order N, T fixed queries and S advice bits, the submission proposes success at most ½ + O((T² + ST)/N).

**Verification.** Under review. The earlier note included a logarithmic factor. The new stopping and drift arguments await independent review and a matching algorithm remains open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks. The fixed-coefficient model follows Dinur, Keller and Marmor.

## Sources

- [Original question](<https://aicr.info/c/0061/>)
- [GitHub PR #319](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/319>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/459f3e3347402ee013118f8a0dbd075a0f9c50b0/c/0061/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/459f3e3347402ee013118f8a0dbd075a0f9c50b0/c/0061/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/459f3e3347402ee013118f8a0dbd075a0f9c50b0/c/0061/latex/proof.tex>)
- [Dinur, Keller and Marmor, §3.3](<https://arxiv.org/abs/2505.00894v3>)
- [Earlier research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a7012db8caa858479906aa6aea5d1b70274fd318/c/0061/pdf/proof.pdf>)
- [Earlier checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a7012db8caa858479906aa6aea5d1b70274fd318/c/0061/check.py>)
- [Source paper](<https://eprint.iacr.org/2025/783>)
