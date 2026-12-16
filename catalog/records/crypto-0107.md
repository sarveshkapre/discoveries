# Oracle costs for private retrieval with preprocessing

Private information retrieval · 2026-12-15 · Proposed bound

**Question.** How many distinct oracle inputs can an adaptive private lookup require?

**Result.** For a fully black-box construction with error at most 1/20, near-linear preprocessing outside key generation and at most √N stored bits read, the proposed worst-case lower bound is (½ − o(1)) log₂ N distinct inputs per lookup.

**Verification.** Under review. The model assumes negligible distinguishing advantage after polynomially many learning lookups. Lean covers finite inequalities. The reduction and unrestricted question remain open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks. The argument builds on Lin, Mook and Wichs and the disclosure method of Canetti, Holmgren and Richelson.

## Sources

- [Original question](<https://aicr.info/c/0107/>)
- [GitHub PR #321](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/321>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a80f0e125053482e2ed2259decdd4e63d708f03a/c/0107/pdf/proof.pdf>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a80f0e125053482e2ed2259decdd4e63d708f03a/c/0107/latex/proof.tex>)
- [Lean · PrefixLearning.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a80f0e125053482e2ed2259decdd4e63d708f03a/c/0107/lean/PrefixLearning.lean>)
- [Hoover, Persiano and Yeo, Remark 4.10](<https://arxiv.org/abs/2607.06451v3>)
