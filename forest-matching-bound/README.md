# A formula bound for forests in terms of the matching number

For a finite acyclic graph with cross-edge matching number at most m, choose integers 0 < h < d such that m is at most the binomial coefficient d choose h. The corresponding star formula can be built with 2(d−1) intersections.

## Scope

The Lean theorem is stated on the complement of the cross edges of a simple graph on two finite shores. It supplies an upper bound for all allowed d and h without claiming optimality.

## Compared declarations

- [`PEqualNP.SparseSharing.MatchingBound`](PEqualNP/SparseSharing/MatchingBound.lean)  
  If the matching number is at most m and m is at most d choose h with 0 < h < d, formula cost 2(d−1) suffices on the cross edges of an acyclic graph.

## Sources and earlier formalizations

- Sarvesh Kapre. [A formula bound for forests in terms of the matching number](https://github.com/sarveshkapre/pequalnp-proofs/blob/f09b97070d895f0dfdff87a63ca79a1a9d38923c/notes/star-intersection-atlas/four-gate-sharing/matching-bound/README.md). Formalizes.
- [Star-intersection model and sharing examples](https://github.com/open-goat/pequalnp-proofs/discussions/23239). Background.
- pjscruggs. [Antichain construction](https://github.com/pjscruggs/pequalnp-proofs/blob/42423ae1a3fa6fcf725671b247fe7d18ab2b2d00/notes/star-intersection-atlas/larger-planes.md). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/f09b97070d895f0dfdff87a63ca79a1a9d38923c/lean/PEqualNP/SparseSharing). Adapted from these pinned Lean sources using public imports, exposed definitions and standalone challenge statements.
- [Earlier Lean work](https://github.com/pjscruggs/pequalnp-proofs/blob/7da7d81614b93ea808c11ac27f27136942fec385/notes/star-intersection-atlas/TwoIntersections.lean). The earlier circuit framework and two-gate classification are due to pjscruggs.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/988b680d249ffb31e141fa4269f5f73907fcf1a4/notes/star-intersection-atlas/sparse-sharing/README.md). The proof uses the rooting lemma of the earlier forest simulation.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
