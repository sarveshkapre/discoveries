# Eventual quasipolynomials for greedy Bₕ[g] sequences

For each fixed g ≥ 1 and k ≥ 0, wₖ₊₁(h,g) is eventually quasipolynomial in h with exact degree k on every residue class. Start at zero and count unordered multisets of h terms with repetition, allowing at most g representations of each sum.

[Literal](greedy-gamma7/bhg/Literal.lean) · [GeneralDegree](greedy-gamma7/bhg/GeneralDegree.lean)

## Verification

On December 13 all 24 modules recompiled. The literal theorem and the identification at multiplicity one depend only on standard Lean axioms. No priority claim is made.

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Set `MATHLIB_ROOT` to the compiled Mathlib directory. Run `bash greedy-gamma7/bhg/verify.sh` here. It builds the earlier unique-sum case first, followed by the general result and the literal multiset statement.

Sarvesh Kapre directed the research. OpenAI Codex assisted with the arguments, formalization and verification.

[Eventual quasipolynomials for greedy Bₕ[g] sequences](../../catalog/records/greedy-bounded-representations.md)
