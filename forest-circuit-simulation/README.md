# Simulating shared intersections by formulas on unions of forests

In the star-intersection model, suppose a bipartite graph is given by the cross edges of a list of acyclic graphs of length a. A circuit using k intersections gives a formula using 2a(4k+1) intersections. This gives an upper bound of 8k+2 for one forest.

## Scope

The statement allows overlap between acyclic layers. It is a linear simulation for bounded arboricity. It does not assert an optimal constant or the later vanishing relative saving.

## Compared declarations

- [`PEqualNP.SparseSharing.Arboricity`](PEqualNP/SparseSharing/Arboricity.lean)  
  For any list of acyclic layers, the complement of their cross edges has a formula of cost twice the list length times 4k+1 whenever it has a cost-k circuit in the zero-set model.

## Sources and earlier formalizations

- Sarvesh Kapre. [Simulating shared intersections by formulas on unions of forests](https://github.com/sarveshkapre/pequalnp-proofs/blob/988b680d249ffb31e141fa4269f5f73907fcf1a4/notes/star-intersection-atlas/sparse-sharing/README.md). Formalizes.
- [Star-intersection model and the sharing question](https://github.com/open-goat/pequalnp-proofs/discussions/23239). Background.
- pjscruggs. [Operand signatures in the larger-plane argument](https://github.com/pjscruggs/pequalnp-proofs/blob/42423ae1a3fa6fcf725671b247fe7d18ab2b2d00/notes/star-intersection-atlas/larger-planes.md). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/988b680d249ffb31e141fa4269f5f73907fcf1a4/lean/PEqualNP/SparseSharing). Module-system port of the pinned Lean proofs with separate standalone statements and original notices retained.
- [Earlier Lean work](https://github.com/pjscruggs/pequalnp-proofs/blob/7da7d81614b93ea808c11ac27f27136942fec385/notes/star-intersection-atlas/TwoIntersections.lean). The two-intersection classification is due to pjscruggs. The included SixSharing files retain the earlier classification and its extension to three gates.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
