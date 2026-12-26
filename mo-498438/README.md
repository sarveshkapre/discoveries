# An orientation obstruction in a connected regular bipartite graph

A connected bipartite graph of degree eight with 128 vertices on each side admits at most 144 vertices of indegree at least seven in any orientation. The edge-count bound would give 146.

## Scope

The merged contribution was a statement. The proof here supplies a connected construction. Genbox gave a separate refutation of the orientation claim.  
[Left to Solve](https://lefttosolve.com/p/mo-498438) · [Formal refutation](https://github.com/lefttosolve2/open-math-agents/pull/45650)

This settles the fixed-part-size follow-up to MathOverflow 498438. The construction connects sixteen blocks by cyclically reassigning edges. It does not impose the hypercube graph structure. Earlier examples in the discussion and the separate Lean proof used disconnected graphs.

## Compared declarations

- [`OMA.disproof`](Development.lean)  
  The part sizes of the hypercube do not guarantee attainment of the orientation bound.
- [`MO498438.strong_upper_bound`](Development.lean)  
  At most 144 vertices have indegree at least seven in any edge orientation of the example.
- [`MO498438.connected_counterexample`](Development.lean)  
  The connected degree-eight graph has 128 vertices of each color and the stated obstruction for every orientation.

## Sources and earlier formalizations

- [MathOverflow 498438](https://mathoverflow.net/questions/498438). Formalizes.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/community/left-to-solve/44428/mo-498438.lean). The formal statement from the public archive. Its placeholder has been replaced by an explicit proposition. The separate proof by Sarvesh Kapre is licensed here under Apache 2.0.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/44428). Statement and discussion by Sarvesh Kapre. The status of this pull request is separate from the proof in this project.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/proofs/mo-498438.lean). The separate formalization uses disconnected components. This proof includes connectedness and the stronger bound for its graph.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/45650). The related public contribution by @Genbox. No proof code from this separate submission is imported here.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
