# Exponential growth of initial-permutable binary words

The successive ratios of [OEIS A297789](https://oeis.org/A297789) oscillate. What happens if we average growth over the whole word?

For words of length 2n−1 counted up to complementation, the nth root converges to a number strictly between 1.624 and 1.628. A single reserved column converts freely chosen boundary bits into a valid word, whatever the number of rows. This gives converging upper and lower bounds from positive transfer matrices.

[Theorem 1 in Lean](proof/A297789RootGrowth.lean) · [Proof guide and build instructions](proof/README.md) · [Zenodo software v1.0.0](https://doi.org/10.5281/zenodo.25506458) · [Claim record](../../catalog/records/a297789-growth.md) · [Earlier parity and ratio results](../initial-permutable-words/README.md)

Sarvesh Kapre directed the investigation. OpenAI Codex developed the growth argument and implemented the Lean proof and numerical checks. The proof starts with the odd-prefix definition. The limit and spectral bounds use standard Lean axioms. The strict numerical enclosure additionally uses native evaluation for one finite integer check, with a separate [dense matrix calculation](proof/tests/crosscheck.py). The earlier Palomar registration covers different statements.
