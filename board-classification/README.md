# The unique five-by-six quadrangle obstruction

For five-by-six boards the row and column permutations of one quadrangle are exactly the boards that require four paid unions on their zero sets. All other boards have a formula with three paid unions. Intersections are free.

## Scope

The quadrangle witness is due to pjscruggs. The theorem covers its full orbit and every other five-by-six board. Cost in the complementary circuit model counts intersections. No unrestricted complexity lower bound is claimed.

## Compared declarations

- [`PEqualNP.Atlas56.FullClassification`](PEqualNP/Atlas56/FullClassification.lean)  
  For the five-by-six zero boards, the quadrangle orbit is exactly the class requiring four paid unions. Every other board has the displayed three-union formula.

## Sources and earlier formalizations

- Sarvesh Kapre. [The unique five-by-six quadrangle obstruction](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-guide-quadrangle.md). Formalizes.
- [Research guide for The unique five-by-six quadrangle obstruction](https://sarveshkapre.com/projects/p-vs-np/the-price-of-reuse/). Formalizes.
- [Original problem for The unique five-by-six quadrangle obstruction](https://github.com/open-goat/pequalnp-proofs/discussions/19729). Background.
- [Public result for The unique five-by-six quadrangle obstruction](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19913424). Formalizes.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/a4cb83d5c019ce69715de84fbeece5a6b8b62579/lean/PEqualNP/Atlas56/FullClassification.lean). The original development at its public commit. This port includes the local imports used by the proofs, introduces Lean module headers and extracts independent theorem statements.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/931bd355d05b1660f34fa87d3e1082a8fc4f96cf/lean/PEqualNP/Quadrangle/LowerBound.lean). Earlier formalization of pjscruggs’s specific quadrangle lower bound. The present comparison checks the classification using its separate structural proof.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
