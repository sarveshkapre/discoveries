# Correctness in three-move blind signatures

Blind signatures · 2026-12-15 · Literature comparison

**Question.** Does the three-move discrete-log construction meet both versions of c/0014 in the random oracle model?

**Result.** Chairattana-Apirom, Reichle and Tessaro give the three-move construction with negligible error. The note compares that guarantee with probability-one correctness using a fallback of Bobolz et al.

**Verification.** Under review. Lean covers the finite table calculation. The hash interface and adaptive argument await review. The two-move question c/0013 remains open.

**Method and credit.** OpenAI Codex prepared the comparison under Sarvesh Kapre’s direction. The construction and fallback are prior work.

## Sources

- [Original question](<https://aicr.info/c/0014/>)
- [GitHub PR #328](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/328>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/edbdcf9338ca90ab2196c024a6af08fd07fed28a/c/0014/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/edbdcf9338ca90ab2196c024a6af08fd07fed28a/c/0014/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/edbdcf9338ca90ab2196c024a6af08fd07fed28a/c/0014/latex/proof.tex>)
- [Lean · HashTableBound.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/edbdcf9338ca90ab2196c024a6af08fd07fed28a/c/0014/lean/HashTableBound.lean>)
- [Bobolz et al.’s witness fallback, p. 38](<https://opencryptology.org/2025/2156/versions/20260428T172000Z.pdf#page=38>)
- [Earlier research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/3d678160b18cdfaa07a286aa0facb3110c1df426/c/0014/pdf/proof.pdf>)
- [Earlier source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/3d678160b18cdfaa07a286aa0facb3110c1df426/c/0014/latex/proof.tex>)
- [Chairattana-Apirom, Reichle and Tessaro](<https://eprint.iacr.org/2026/2309>)
