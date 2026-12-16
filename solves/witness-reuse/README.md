# Reusing earlier witnesses in an integer walk

W ≤ D if each witnessed rise has a witness at distance ≤ 38 or a window requiring at most three earlier starts. A counterexample needs at least 52 steps and a prefix of height gain at least 12.

[Result](Result.lean) · [Results](Results.lean)

## Verification

The 48 modules use Lean 4.33.1. The finite searches use `native_decide` and trust the compiler. The unrestricted inequality remains open.

The default Lake target prepares the supporting modules. Run the [full replay](reproduce.sh) for the final theorems, including [the length and height restrictions](Size.lean). It compiles the search routines from the Lean sources and runs `leanchecker` over all 48 modules. Use a clean copy with the pinned Mathlib checkout and the Lean C compiler available.

    lake exe cache get
    lake build Theory
    LEAN_PATH="$(lake env printenv LEAN_PATH)" sh reproduce.sh

Sarvesh Kapre directed the research. OpenAI Codex assisted with the arguments, formalization and verification.

[Reusing witnesses in integer walks](../../catalog/records/chardine-reuse-walks.md)
