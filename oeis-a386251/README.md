# Infinite counterexamples for diagonal walks with four steps

For every integer L at least 235, dimension L² − 39 admits a primitive closed four-step walk of total length 4L, strictly shorter than every admissible triangle in that dimension.

## Scope

Kapre’s statement submission closed without merging. Kolin Huang gave earlier counterexamples. Left to Solve credits bigdegenenergy for formalizing a known refutation. No priority is claimed here.  
[Left to Solve](https://lefttosolve.com/p/oeis-a386251) · [Formal refutation](https://github.com/lefttosolve2/open-math-agents/pull/241825)

This disproves the assertion that a triangle always attains the minimum under the stated conventions. It does not compute the absolute minimum. The earlier family of Kolin Huang uses L² − 30.

## Compared declarations

- [`OMA.disproof`](Development.lean)  
  The minimum in the diagonal-walk problem need not be attained by a triangle.
- [`HohnA386251.infinite_counterexamples`](Development.lean)  
  In each dimension L² − 39 with L at least 235 a four-step walk of total length 4L beats every triangle.

## Sources and earlier formalizations

- Charles L. Hohn. [OEIS A386251](https://oeis.org/A386251). Formalizes.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/evidence/lean/files/7bb374b97f2ed0b188cc0d3df3d0d933ce7f5bdb/oeis-a386251.lean). The formal statement from the public archive. Its placeholder has been replaced by an explicit proposition. The separate proof by Sarvesh Kapre is licensed here under Apache 2.0.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/44128). Statement and discussion by Sarvesh Kapre. The status of this pull request is separate from the proof in this project.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/proofs/oeis-a386251.lean). A separate proof treats a finite counterexample. This project also verifies an infinite family in the explicit walk model.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/241825). The related public contribution by @bigdegenenergy. No proof code from this separate submission is imported here.
- [Earlier Lean work](https://github.com/kolinhuang0427/open-math-results/tree/8c1bb3ab2f2fa87735d4e5db802d3c4ede8532a5/targets/oeis-A386251). Kolin Huang’s earlier infinite family has a different dimension shift.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
