# What local optimality implies for one-round cycle coloring

**Literature update.** Flin and coauthors gave bounds. Kapre’s December 13 proof optimizes the nested family. Moschovakos’s December 16 Theorem 1 gives the complementary error rate for all measurable rules and attains it there. Its global upper bound belongs to that later paper. [Comparison and sources](../../PRIORITY.md#cycle-cut-unequal-supremum)

Every Borel rule satisfies 2λ₃ < 0.761202830149, strictly below the triangle relaxation (5 + 4√2)/14.

A tie-resolved best response cuts exactly 3/4, below a four-letter example. Any rule above 0.758841614915536 must agree with its simultaneous reflection on more than 0.035366459662144 of triples.

[StrictGap](StrictGap.lean) · [Sharp](Sharp.lean) · [Stronger](Stronger.lean) · [Threshold](Threshold.lean)

## Verification

The archived replay covers all 44 modules under Lean 4.33.1. The recorded axiom reports use only standard Lean axioms. No claim of peer review is made.

Use the pinned toolchain and Mathlib revision in this folder. Run `lake exe cache get` followed by `lake build`. To check a particular module separately, use `lake env lean` with its filename.

Sarvesh Kapre directed the research. OpenAI Codex assisted with the arguments, formalization and verification.

[A strict gap for one-round cycle cuts](../../catalog/records/cycle-gap-rectangles.md) · [Limits of the local optimality test](../../catalog/records/cycle-variation-reflection.md)
