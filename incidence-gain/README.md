# The maximum signed incidence score with three intersections

On a finite projective plane of order q at least sixteen, a circuit with free unions of point and line stars and up to three paid intersections has maximum score 10q − 2. The score subtracts false positives from true positives. A three-gate construction attains it with no false positives.

## Scope

The construction applies already at order three. The optimality proof requires order at least sixteen. The two-intersection formula is outside this comparison.

## Compared declarations

- [`GainRealize.attained`](PEqualNP/ThreeGateGain/GainRealize.lean)  
  For order at least three, a three-intersection circuit attains score 10q − 2 without false positives.
- [`PEqualNP.ThreeGateGain.exact_maximum`](PEqualNP/ThreeGateGain/Exact.lean)  
  For a finite projective plane of order at least sixteen, 10q − 2 is the largest score for at most three paid intersections.

## Sources and earlier formalizations

- Sarvesh Kapre. [The maximum signed incidence score with three intersections](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-guide-three-intersection-gain.md). Formalizes.
- [Research guide for The maximum signed incidence score with three intersections](https://sarveshkapre.com/projects/p-vs-np/three-intersections-on-a-plane/). Formalizes.
- [Original problem for The maximum signed incidence score with three intersections](https://github.com/open-goat/pequalnp-proofs/discussions/19729). Background.
- [Public result for The maximum signed incidence score with three intersections](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19929446). Formalizes.
- [Related result for The maximum signed incidence score with three intersections](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19932071). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/b78e2d07f907783d707957b1d592d8b4d40d4a08/lean/PEqualNP/ThreeGateGain/Exact.lean). The original development at its public commit. This port includes the local imports used by the proofs, introduces Lean module headers and extracts independent theorem statements.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
