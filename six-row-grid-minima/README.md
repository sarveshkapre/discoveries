# Exact deletion minima for unique Hamiltonian cycles on six-row grids

The minimum number of vertices to delete from a six-row grid of length n to leave a unique Hamiltonian cycle is 2⌊n/5⌋ + 2 from n = 16 onward. A finite certificate gives all earlier values from n = 2. The bounds include constructions attaining the minima.

## Scope

Undirected cycles are identified by their edge sets. Only width six is treated. Maxime Jaccon posed the problem, Rob Pratt and Tomas Sirgedas supplied finite results, and an earlier collective project gave a linear lower bound for several widths.

## Compared declarations

- [`GridWidthSix.literal_exact_grid_minimum`](GridWidthSixLiteralExact.lean)  
  From length sixteen onward the formula is both a lower bound and attainable by a grid with one undirected Hamiltonian cycle.
- [`GridWidthSix.literal_exact_all_lengths`](GridWidthSixLiteralExact.lean)  
  The piecewise minimum holds at every length at least two.
- [`GridWidthSix.literal_short_values`](GridWidthSixLiteralExact.lean)  
  The fourteen small values are explicit.

## Sources and earlier formalizations

- Sarvesh Kapre. [Exact deletion minima for unique Hamiltonian cycles on six-row grids](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/six-row-grid-minima/paper.pdf). Formalizes.
- Maxime Jaccon. [Unique loop on a rectangular grid](https://math.stackexchange.com/questions/5109188/minimum-number-of-forbidden-cells-for-a-unique-loop-on-m-times-n-grid). Background.
- Tomas Sirgedas. [Finite grid data](https://gist.github.com/TomasSirgedas/e3b991bc50bde1d7bb4538c549d2782c). Background.
- [Earlier width classification](https://collective-evidence-79c148.workspace-350227.chatgpt.site/grid-classification/grid_width_classification.html). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/six-row-grid-minima). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
