# Stabilization for directed multigraphs without isolated vertices

With 2k at most n, the number of unlabeled directed multigraphs with n arcs and 2n − k nonisolated vertices stabilizes at the value for 2k arcs and 3k vertices, in the component model specified here.

## Scope

Kapre contributed the formal statement. This package checks a separate argument for stabilization. Left to Solve accepted the proof by asher-lanzone.  
[Left to Solve](https://lefttosolve.com/p/oeis-a136564) · [Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/58611)

The model uses multisets of component isomorphism types with loops and parallel arcs allowed. The relation to A144047 uses the displayed convention for its initial value. A separate proof of the same statement is linked.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  The stable value at every positive admissible size agrees with the specified sequence A144047.
- [`StableDigraph.stabilization`](Development.lean)  
  For at least 2k arcs, the counts with vertex deficit k agree with the value at 2k arcs.

## Sources and earlier formalizations

- [OEIS A136564](https://oeis.org/A136564). Formalizes.
- [OEIS A144047](https://oeis.org/A144047). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/community/left-to-solve/53258/oeis-a136564.lean). The formal statement from the public archive. Its placeholder has been replaced by an explicit proposition. The separate proof by Sarvesh Kapre is licensed here under Apache 2.0.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/53258). Statement and discussion by Sarvesh Kapre. The status of this pull request is separate from the proof in this project.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/proofs/oeis-a136564.lean). A separate formalization of the same stabilization problem.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/58611). The related public contribution by @asher-lanzone. No proof code from this separate submission is imported here.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
