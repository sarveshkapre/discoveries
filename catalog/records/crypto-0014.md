# Correctness in three-move blind signatures

Blind signatures · 2026-12-13 · Literature comparison

**Question.** Does the three-move discrete-log construction meet both versions of c/0014 in the random oracle model?

**Result.** Chairattana-Apirom, Reichle and Tessaro give the three-move construction with negligible error. The note compares that guarantee with probability-one correctness and proposes applying the witness fallback of Bobolz et al.

**Verification.** Public fork · informal comparison. The comparison assumes opaque group elements can be passed to the hash oracle. The adaptive argument awaits independent review. It does not address the two-move question c/0013.

**Method and credit.** OpenAI Codex prepared the comparison under Sarvesh Kapre’s direction. The construction and fallback are prior work.

## Sources

- [Original question](<https://aicr.info/c/0014/>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/3d678160b18cdfaa07a286aa0facb3110c1df426/c/0014/pdf/proof.pdf>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/3d678160b18cdfaa07a286aa0facb3110c1df426/c/0014/latex/proof.tex>)
- [Chairattana-Apirom, Reichle and Tessaro](<https://eprint.iacr.org/2026/2309>)
- [Bobolz et al.](<https://opencryptology.org/2025/2156/versions/20260428T172000Z.pdf#page=38>)
