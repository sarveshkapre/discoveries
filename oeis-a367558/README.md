# Growth of Manhattan-decreasing knight paths

For corner-to-corner knight paths that decrease Manhattan distance at every move on a square board, the ratio of consecutive counts tends to the unique real root of d³ − 4d² − 8d − 4 = 0.

## Scope

The index is the side length. The four allowed moves and the board constraints are in the Challenge. Alexander Kuleshov supplied the sequence, and Václav Kotešovec conjectured its limit. The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  For corner-to-corner knight paths that decrease Manhattan distance at every move on a square board, the ratio of consecutive counts tends to the unique real root of d³ − 4d² − 8d − 4 = 0.

## Sources and earlier formalizations

- Sarvesh Kapre. [Growth of Manhattan-decreasing knight paths](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a367558.md). Formalizes.
- [OEIS A367558](https://oeis.org/A367558). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/247d5d3dea55a060694d685529827ff34960db58/statements/oeis-a367558.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/247d5d3dea55a060694d685529827ff34960db58/proofs/oeis-a367558.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
