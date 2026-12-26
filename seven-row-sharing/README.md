# Two seven-by-seven witnesses for savings from shared intersections

With unions of row and column stars free, each of two explicit graphs has circuit cost three and formula cost four. The first graph has no four-cycle. The second is a tree. Both costs are stated on the zero sets of the same matrices as the respective graph properties.

## Scope

These are two individual 7 by 7 witnesses. No minimum tree order, deletion claim or four-versus-five example is included. The zero-set formulation interchanges unions and intersections.

## Compared declarations

- [`PEqualNP.C4FreeSharing.ExactGap`](PEqualNP/C4FreeSharing/ExactGap.lean)  
  The first seven-row graph has no four-cycle, admits a three-gate circuit but no two-gate circuit, and has formula cost four.
- [`PEqualNP.ForestSharing.ExactGap`](PEqualNP/ForestSharing/ExactGap.lean)  
  The second seven-row graph is a tree with optimal circuit cost three and optimal formula cost four.

## Sources and earlier formalizations

- Sarvesh Kapre. [Two seven-by-seven witnesses for savings from shared intersections](https://github.com/sarveshkapre/pequalnp-proofs/blob/d4f317a2e82cf9421d66311ac73006d71e830ae4/notes/star-intersection-atlas/forest-sharing/README.md). Formalizes.
- [Star-intersection model and the sharing question](https://github.com/open-goat/pequalnp-proofs/discussions/23239). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/d4f317a2e82cf9421d66311ac73006d71e830ae4/lean/PEqualNP/ForestSharing). Module-system port of the pinned Lean proofs with separate standalone statements and original notices retained.
- [Earlier Lean work](https://github.com/pjscruggs/pequalnp-proofs/blob/7da7d81614b93ea808c11ac27f27136942fec385/notes/star-intersection-atlas/TwoIntersections.lean). The two-intersection classification is due to pjscruggs. The included SixSharing files retain the earlier classification and its extension to three gates.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/4d9459b728c5df44552957836e6f7df3461c19e7/notes/star-intersection-atlas/c4-free-sharing). The earlier seven-row witness and its dependencies have identical Git blob hashes in the later tree development.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/aee10584644a7ea1a60706a18cba658e980df159/notes/star-intersection-atlas/three-intersection-sharing). The three-gate normal forms are from the earlier sharing development with ChatGPT Pro.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
