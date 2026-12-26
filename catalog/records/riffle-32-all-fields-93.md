# At least 93 terms for two-block riffle rank on 32 symbols

Algebraic complexity · 2026-11-26 · Computer-assisted lower bound

**Question.** How few shared first factors can represent the two-block equality tensor, allowing target-dependent overlapping decoders?

**Result.** Every field requires at least 93 terms for 32 symbols. Four rectangular exclusions yield at least 78 terms for 17 targets, followed by fifteen shortening steps. Attainment at 93 is open.

**Verification.** Public fork argument and reproduced exact checks. Seven modules passed kernel replay. The product-code reduction is written and the end-to-end statement is not formalized..

**Method and credit.** Apply the Mirandola–Zémor code-product theorem and bound block sizes after contraction. Independent integer partition maxima were 55, 57, 59 and 61, all below 64.

**In this archive.** [All-field lower bounds for two-block riffle rank](<../../solves/riffle-rank-lower-bound/>)

## Sources

- [Pinned fork proof](<https://github.com/sarveshkapre/pequalnp-proofs/tree/09f14ae39e894fbee892775dd9399b19c12df1f5/notes/riffle-rank-lower-bound>)
- [Mirandola and Zémor](<https://arxiv.org/abs/1501.06419>)
- [Riffle rank · supporting code v1.0.0](<https://doi.org/10.5281/zenodo.25657396>)
