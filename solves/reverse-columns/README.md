# Bounding columns in a factorization Möbius recurrence

Four specified classes together cost at most 3445/4608 of the output weight τ(T), less than 3/4. They cover all nonzero terms of loss at most three. Higher losses remain open.

The two contributions to the bound are 257/512 + 2/9 from the handled terms and [12/512 from the exchange argument](Bridge.lean). Their sum is 3445/4608.

[ReverseBound](ReverseBound.lean) · [ObstructShared](ObstructShared.lean) · [FourthCost](FourthCost.lean)

## Verification

The archived replay covers all 77 modules under Lean 4.33.1. The recorded axiom reports use only standard Lean axioms. No claim of peer review is made.

Use the pinned toolchain and Mathlib revision in this folder. Run `lake exe cache get` followed by `lake build`. To check a particular module separately, use `lake env lean` with its filename.

Sarvesh Kapre directed the research. OpenAI Codex assisted with the arguments, formalization and verification.

[A column bound for the factorization recurrence](../../catalog/records/factorization-reverse-columns.md)
