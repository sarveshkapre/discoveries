# A two-value law for unordered factorizations

For k entries of product n = w²d with an entry divisible by w > 1, if d is squarefree or Ω(d) ≤ 3 then |μ(T)| is ⌊M(T)/k⌋ or one more and is less than n. M counts distinct words. At d = 16 the two-value law can fail.

[Range](Range.lean)

## Verification

The archived replay covers all 72 modules under Lean 4.33.1. The recorded axiom reports use only standard Lean axioms. No claim of peer review is made.

Use the pinned toolchain and Mathlib revision in this folder. Run `lake exe cache get` followed by `lake build`. To check a particular module separately, use `lake env lean` with its filename.

Sarvesh Kapre directed the research. OpenAI Codex assisted with the arguments, formalization and verification.

[Two possible Möbius values for unordered factorizations](../../catalog/records/factorization-word-band.md)
