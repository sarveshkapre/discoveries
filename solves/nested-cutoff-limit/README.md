# The exact limit of nested cutoffs for one-round cycle coloring

**Literature update.** Flin and coauthors gave bounds. Kapre’s December 13 proof optimizes the nested family. Moschovakos’s December 16 Theorem 1 gives the complementary error rate for all measurable rules and attains it there. Its global upper bound belongs to that later paper. [Comparison and sources](../../PRIORITY.md#cycle-cut-unequal-supremum)

The supremum P over finite nested rules satisfies 0.75884161491553714523 < P < 0.75884161491553714524. It is irrational and is never attained by a finite uniform rule. This gives a lower bound on 2λ₃.

[Supremum](Supremum.lean) · [Strict](Strict.lean)

## Verification

The archived replay covers all 23 modules under Lean 4.33.1. The recorded axiom reports use only standard Lean axioms. No claim of peer review is made.

Use the pinned toolchain and Mathlib revision in this folder. Run `lake exe cache get` followed by `lake build`. To check a particular module separately, use `lake env lean` with its filename.

Sarvesh Kapre directed the research. OpenAI Codex assisted with the arguments, formalization and verification.

[The exact limit of nested cycle cutoffs](../../catalog/records/cycle-cut-unequal-supremum.md)
