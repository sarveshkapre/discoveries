# The free-parameter all-field riffle lower bound

Algebraic complexity · 2026-11-26 · Formal proof

**Question.** What lower bound follows from packing and shortening the shared columns?

**Result.** For every field and 1 ≤ m ≤ n, the width is at least n − m + ⌈2nm/(m+1)⌉. Optimizing gives at least 3n − O(√n), including 81 at n = 32.

**Verification.** Public fork. The general lower bound and square-root specialization passed Lean kernel replay. Later arguments sharpen the asymptotic deficit..

**Method and credit.** Use a rank bound for two-variable restrictions and specialize the field-extension argument to the original tensor.

**In this archive.** [All-field lower bounds for two-block riffle rank](<../../solves/riffle-rank-lower-bound/>)

## Sources

- [Pinned fork proof](<https://github.com/sarveshkapre/pequalnp-proofs/tree/09f14ae39e894fbee892775dd9399b19c12df1f5/notes/riffle-rank-lower-bound>)
- [Mirandola and Zémor](<https://arxiv.org/abs/1501.06419>)
- [Riffle rank · supporting code v1.0.0](<https://doi.org/10.5281/zenodo.25657396>)
