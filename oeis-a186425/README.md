# A golden-ratio limit for antidiagonal sums

For a triangle satisfying Granvik’s recurrence and boundary conditions, the ratio of successive antidiagonal sums tends to the golden ratio.

## Scope

The input is the defining triangle A179748. Sequence index zero corresponds to index one in A186425. The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  For a triangle satisfying Granvik’s recurrence and boundary conditions, the ratio of successive antidiagonal sums tends to the golden ratio.

## Sources and earlier formalizations

- Sarvesh Kapre. [A golden-ratio limit for antidiagonal sums](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a186425.md). Formalizes.
- [OEIS A186425](https://oeis.org/A186425). Background.
- [Original question](https://math.stackexchange.com/questions/164510/does-this-ratio-converge-to-the-golden-ratio). Background.
- [OEIS A179748](https://oeis.org/A179748). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/statements/oeis-a186425.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a186425.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
