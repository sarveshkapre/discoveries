# A logarithmic deficit in the general two-block lower bound

Algebraic complexity · 2026-11-26 · Formal proof

**Question.** How large must the two-block riffle rank be as the alphabet grows?

**Result.** Over every field and for every n ≥ 1 the exact rank is at least 3n − ⌊log₂ n⌋ − 2. This gives 89 at n = 32 and 184 at n = 64.

**Verification.** Public fork. RiffleLower.pair_log_lower compiled and replayed against the hash-pinned upstream definition..

**Method and credit.** Repeat a target quotient and combine it with one-column shortening. Apply the result to the original two-block identity definition.

**In this archive.** [All-field lower bounds for two-block riffle rank](<../../solves/riffle-rank-lower-bound/>)

## Sources

- [Pinned fork proof](<https://github.com/sarveshkapre/pequalnp-proofs/tree/09f14ae39e894fbee892775dd9399b19c12df1f5/notes/riffle-rank-lower-bound>)
- [Mirandola and Zémor](<https://arxiv.org/abs/1501.06419>)
- [Riffle rank · supporting code v1.0.0](<https://doi.org/10.5281/zenodo.25657396>)
