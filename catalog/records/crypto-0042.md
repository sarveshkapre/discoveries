# Fixed and independent noise at the same cutoff

Cryptography · 2026-12-15 · Partial result

**Question.** Can a change in the noise model preserve negligible success at an exact search cutoff?

**Result.** The submission proposes a two-way transfer of negligible success for the same solver at each fixed density, with a separate comparison for affine-code experiments.

**Verification.** Under review. Lean covers four finite identities. The asymptotic proof awaits review and the encryption question remains open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks. Jain et al. studied exact LPN for planted-secret recovery with dense random matrices.

## Sources

- [Original question](<https://aicr.info/c/0042/>)
- [GitHub PR #332](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/332>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/37717849964bba854b9f5a1645564f4a52b0cac0/c/0042/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/37717849964bba854b9f5a1645564f4a52b0cac0/c/0042/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/37717849964bba854b9f5a1645564f4a52b0cac0/c/0042/latex/proof.tex>)
- [Lean · Mask.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/37717849964bba854b9f5a1645564f4a52b0cac0/c/0042/lean/Mask.lean>)
- [Jain et al.](<https://eprint.iacr.org/2012/513>)
