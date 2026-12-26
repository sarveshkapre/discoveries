# Alternating digraph connectivity and the bipartite incidence graph

For each directed adjacency matrix of order at least two, connectivity of its bipartite incidence graph is equivalent to strong connectivity of both common-neighbor relations. The corresponding counts agree.

## Scope

Kapre contributed the formal statement. This package includes a pointwise equivalence. Genbox gave a separate proof of the count.  
[Left to Solve](https://lefttosolve.com/p/oeis-a005333) · [Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/50615)

This is the pointwise equivalence and counting consequence for the stated matrix and relation conventions in the conjecture of Lorenzo Sauras Altuzarra. A separate proof of the counting statement is cited.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  Counting the two connectivity tests gives the same result for every matrix order above one.
- [`OMA.S_oeis_a005333.connected_iff`](Development.lean)  
  For each matrix of order at least two the incidence graph criterion is equivalent to both common-neighbor tests.

## Sources and earlier formalizations

- Lorenzo Sauras Altuzarra. [OEIS A005333](https://oeis.org/A005333). Formalizes.
- Broere, Imrich, Kalinowski, Piłśniak. [Common-neighbor relation products, Section 2](https://doi.org/10.1016/j.dam.2018.12.023). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/community/left-to-solve/49982/oeis-a005333.lean). The formal statement from the public archive. Its placeholder has been replaced by an explicit proposition. The separate proof by Sarvesh Kapre is licensed here under Apache 2.0.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/49982). Statement and discussion by Sarvesh Kapre. The status of this pull request is separate from the proof in this project.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/proofs/oeis-a005333.lean). A separate solution to the same counting problem. This port also extracts the criterion for each individual matrix.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/50615). The related public contribution by @Genbox. No proof code from this separate submission is imported here.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
