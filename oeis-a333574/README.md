# Ladder path counts and equality positions in a partition array

The count of Hamiltonian paths with the specified endpoints on the ladder is strictly increasing. Its positive-index range consists exactly of the values selected by Hurt’s square-root criterion in the partition array.

## Scope

Kapre contributed the formal statement. This package also checks an explicit count and monotonicity. Left to Solve accepted xor2k’s separate proof of the ladder identity.  
[Left to Solve](https://lefttosolve.com/p/oeis-a333574) · [Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/52547)

Each path is represented by its edge set with fixed endpoints. An explicit count for n at least two and its monotonicity are separate targets. Another proof on the same public statement is linked below.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  The positive-index ladder counts occur exactly at the selected positions of the partition array.
- [`Hurt.count_general`](Development.lean)  
  The count from width two onward is two more than twice the sum of the preceding integer halves.
- [`Hurt.ladder_increasing`](Development.lean)  
  The ladder counts are strictly increasing for positive widths.

## Sources and earlier formalizations

- Wesley Ivan Hurt. [OEIS A333574](https://oeis.org/A333574). Formalizes.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/community/left-to-solve/47691/oeis-a333574.lean). The formal statement from the public archive. Its placeholder has been replaced by an explicit proposition. The separate proof by Sarvesh Kapre is licensed here under Apache 2.0.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/47691). Statement and discussion by Sarvesh Kapre. The status of this pull request is separate from the proof in this project.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/proofs/oeis-a333574.lean). A separate solution of the same public statement. This port also extracts the exact count and strict growth.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/52547). The related public contribution by @xor2k. No proof code from this separate submission is imported here.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
