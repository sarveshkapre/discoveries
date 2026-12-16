# Joint decoding of two classical bits

Quantum information · 2026-12-15 · Proposed bound

**Question.** If each of two bits is separately readable from one quantum system with error at most ε, how often can one measurement recover both?

**Result.** The submission proposes joint success of at least 1 − (2 + √2)ε up to negligible synthesis error.

**Verification.** Under review. Lean covers quorum arithmetic and measurement inequalities. The circuit implementation and sharpness examples remain informal. The cumulative-cap question is open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks. The note compares prior results of Chailloux, Kerenidis and Sikora and Tavakoli et al. and credits Cojocaru et al. for the single-receiver obstruction.

## Sources

- [Original question](<https://aicr.info/c/0039/>)
- [GitHub PR #333](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/333>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/eab8c924db24458299a2deb568f43b86d38114b8/c/0039/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/eab8c924db24458299a2deb568f43b86d38114b8/c/0039/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/eab8c924db24458299a2deb568f43b86d38114b8/c/0039/latex/proof.tex>)
- [Lean · Joint.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/eab8c924db24458299a2deb568f43b86d38114b8/c/0039/lean/Joint.lean>)
- [Cojocaru et al.](<https://eprint.iacr.org/2026/1072>)
- [Chailloux, Kerenidis and Sikora, Theorem 1](<https://ir.cwi.nl/pub/22153/22153B.pdf#page=3>)
- [Tavakoli et al.](<https://arxiv.org/pdf/2007.16145#page=13>)
