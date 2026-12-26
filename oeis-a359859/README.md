# The two-row grid circle count and its exceptional column

The number of distinct circles in Shannon’s two-row grid equals four times A001859 at n − 1 for n at least two. At n = 1 the count is two, contradicting the proposed all-positive formula.

## Scope

Kapre contributed a statement and a correction. The proof here treats widths at least two separately. Left to Solve found a mismatch between the statement refuted by 3e3dev and the original question.  
[Left to Solve](https://lefttosolve.com/p/oeis-a359859) · [Review and proof](https://github.com/lefttosolve2/open-math-agents/pull/61166)

Circles are counted by center and squared radius. The corrected formula includes all widths from two onward. The separate counterexample at one column is cited below.

## Compared declarations

- [`OMA.disproof`](Development.lean)  
  The formula as stated for all positive widths fails at one column.
- [`Shannon.corrected`](Development.lean)  
  From width two onward the quadruple formula for the circle count is correct.
- [`Shannon.single_column`](Development.lean)  
  With just one column there are precisely two circles.

## Sources and earlier formalizations

- Scott R. Shannon. [OEIS A359859](https://oeis.org/A359859). Formalizes.
- [OEIS A001859](https://oeis.org/A001859). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/community/left-to-solve/49436/oeis-a359859.lean). The formal statement from the public archive. Its placeholder has been replaced by an explicit proposition. The separate proof by Sarvesh Kapre is licensed here under Apache 2.0.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/49436). Statement and discussion by Sarvesh Kapre. The status of this pull request is separate from the proof in this project.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/proofs/oeis-a359859.lean). A separate disproof treats one column. The substantive additional target here is the formula at every other positive width.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/61166). The related public contribution by @3e3dev. No proof code from this separate submission is imported here.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
