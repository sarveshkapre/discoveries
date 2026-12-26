# An irredundant rational 64-column dictionary for six targets

Algebraic complexity · 2026-11-26 · Construction

**Question.** Can an extra column in a six-target dictionary give genuinely different geometry from 63 columns?

**Result.** Over the rationals a translated six-dimensional sign cube gives six decoders for the 32-dimensional identity with 64 columns. No column lies on a target line, all 41,664 triples are independent, and every one-column deletion fails the 63-column target-line bound.

**Verification.** Public fork example and independent local replay of all pairs and triples. The implication about deletions uses the written target-line argument..

**Method and credit.** Pair signs differing in each coordinate to construct the six decoders. Check all triples by exact Gram determinants and apply the known necessary condition at width 63.

**In this archive.** [All-field lower bounds for two-block riffle rank](<../../solves/riffle-rank-lower-bound/>)

## Sources

- [Pinned fork proof](<https://github.com/sarveshkapre/pequalnp-proofs/tree/09f14ae39e894fbee892775dd9399b19c12df1f5/notes/riffle-rank-lower-bound>)
- [Mirandola and Zémor](<https://arxiv.org/abs/1501.06419>)
- [Riffle rank · supporting code v1.0.0](<https://doi.org/10.5281/zenodo.25657396>)
