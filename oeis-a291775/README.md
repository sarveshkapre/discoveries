# Domination numbers for the Sierpiński carpet graphs

For each refinement level n at least two, the domination number in the finite Sierpiński carpet graph with side adjacency is 2^(3n − 2) + 2, attained by an independent dominating set.

## Scope

Kapre contributed the formal statement. This package credits Allan Bickle for the upper construction. Left to Solve accepted k-irona’s separate proof.  
[Left to Solve](https://lefttosolve.com/p/oeis-a291775) · [Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/77207)

The upper construction is credited to Allan Bickle. The result treats finite refinements with the specified adjacency rule, and a separate Lean solution is cited. No claim of priority over other proofs is intended.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  The minimum dominating set has the proposed size at every level from two onward.

## Sources and earlier formalizations

- Allan Bickle. [OEIS A291775](https://oeis.org/A291775). Formalizes.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/community/left-to-solve/51307/oeis-a291775.lean). The formal statement from the public archive. Its placeholder has been replaced by an explicit proposition. The separate proof by Sarvesh Kapre is licensed here under Apache 2.0.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/51307). Statement and discussion by Sarvesh Kapre. The status of this pull request is separate from the proof in this project.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/proofs/oeis-a291775.lean). A separate formal proof of the same numerical formula on the public statement.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/77207). The related public contribution by @k-irona. No proof code from this separate submission is imported here.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
