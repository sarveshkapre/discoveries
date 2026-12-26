# Both phase limits of the trampled carousel

The carousel writes split into alternating maximal runs of ones and larger values. The ratio of successive run lengths of ones tends to 1 + x and the mean in a run of larger values tends to 1/x², where x is the unique positive fixed point of the grouped series.

## Scope

The public submission concerns the statement. The local proof here addresses the two limits. The separate positivity result by max-otc has a different conclusion.

The proof starts from the zero-indexed write rule of Javier Alejandro Cabrera Otten. The other formalization carrying this sequence number uses a two-valued function and proves a positive lower bound. Here both asymptotic limits and the uniqueness of the parameter are required.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  The two families of runs exist, and their ratios and averages converge to the stated functions of the unique positive parameter.

## Sources and earlier formalizations

- Javier Alejandro Cabrera Otten. [OEIS A398367](https://oeis.org/A398367). Formalizes.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/evidence/lean/files/6512b5e4822a7f28d6573fb71966129407edcdd7/oeis-a398367.lean). The formal statement from the public archive. Its placeholder has been replaced by an explicit proposition. The separate proof by Sarvesh Kapre is licensed here under Apache 2.0.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/94421). Statement and discussion by Sarvesh Kapre. The status of this pull request is separate from the proof in this project.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/proofs/oeis-a398367.lean). The separate proof establishes positivity of its own two-valued function. It does not use the carousel write rule.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/87808). The related public contribution by @max-otc. No proof code from this separate submission is imported here.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
