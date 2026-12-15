# Balancing ternary words outside 21 rows

One word achieves |Mᵢ(c,w) − n/3| < i for every shift c on rows 1, 2 and all rows from 24 onward. Rows 3 through 23 remain uncontrolled.

[Uniform](Uniform.lean) · [Threshold](Threshold.lean)

## Verification

The archived replay covers all 46 modules under Lean 4.33.1. The recorded axiom reports use only standard Lean axioms. No claim of peer review is made.

Use the pinned toolchain and Mathlib revision in this folder. Run `lake exe cache get` followed by `lake build`. To check a particular module separately, use `lake env lean` with its filename.

Sarvesh Kapre directed the research. OpenAI Codex assisted with the arguments, formalization and verification.

[Balancing ternary words outside 21 rows](../../catalog/records/tokushige-ternary-uniform.md)
