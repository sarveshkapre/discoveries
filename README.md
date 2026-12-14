# Counting limits and a subset bound for powerful numbers

This package checks six auxiliary results used in [A narrow interval for the density of abundant powerful numbers](https://github.com/sarveshkapre/discoveries/blob/007df8cfa42186a40976c2dd459e912ade8cb919/solves/abundant-powerful-density/paper.pdf). It does not formalize the abundance-density limit law or certify the numerical interval. Nothing here claims priority for the classical square–cube representation or Sperner’s theorem.

| Lean declaration (namespace `A363170`) | What is checked |
| --- | --- |
| `exists_square_cube` | Every positive powerful integer is a positive square times a squarefree cube. |
| `square_cube_unique` | The square and cube factors in that representation are unique. |
| `powerfulCount_eq_sum` | The exact count up to an integer cutoff is a finite sum of integer square roots over squarefree factors. |
| `powerfulCount_tendsto` | Dividing that count by the square root of the cutoff gives a limit equal to the sum of the squarefree weights; no zeta-function evaluation is claimed. |
| `squarefree_factor_tendsto` | For a fixed squarefree factor, its fraction among the powerful integers converges to its normalized weight. |
| `weighted_subset_window_card` | If every weight is at least the width of a half-open interval, subsets with weights in that window form an antichain and have cardinality at most the middle binomial coefficient. |

The independent statements are in `Challenge.lean`. `Solution.lean` proves them against pinned Mathlib, including its Sperner bound. Run `lake build` with the version in `lean-toolchain`; the holes in Challenge are intentional. `comparator.json` names the six results and three definitions to compare.

Sarvesh Kapre directed the work; Codex developed arguments and computations, wrote the Lean proofs, and drafted the preprint. The mathematical background includes Solomon W. Golomb’s *Powerful numbers*, Emanuel Sperner’s antichain theorem and Amiram Eldar’s OEIS A363170. The linked paper discusses JohannesDav’s earlier numerical interval separately.
