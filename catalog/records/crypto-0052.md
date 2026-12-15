# A bound for scattered inverse arguments

Hash-function theory · 2026-12-15 · Partial result

**Question.** Can a short-collision estimate tolerate noncontiguous inverse arguments at each rate?

**Result.** At S = T² and R = C = 2T⁴ the proposed probability bound is O(1/T), allowing T² inverse arguments per rate at scattered locations.

**Verification.** Under review. Lean covers finite replay lemmas. The row permutation and weighted history estimate await review.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks.

## Sources

- [Original question](<https://aicr.info/c/0052/>)
- [GitHub PR #318](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/318>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/b502f03340eadcfa9439eed6fd7b0e2bf501a355/c/0052/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/b502f03340eadcfa9439eed6fd7b0e2bf501a355/c/0052/check_rows.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/b502f03340eadcfa9439eed6fd7b0e2bf501a355/c/0052/latex/proof.tex>)
- [Lean · RowReplay.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/b502f03340eadcfa9439eed6fd7b0e2bf501a355/c/0052/lean/RowReplay.lean>)
