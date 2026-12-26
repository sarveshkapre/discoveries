# Cubic supercongruences for an iterated diagonal exponential transform

Two rational power series satisfying the A362733 differential equations and constant-term conditions yield diagonal coefficients obeying the 3r supercongruence for every odd prime.

## Scope

The proof includes the prime three and the earlier cases of Roberto Blanco Gómez. Sudharsan Rajendiran is credited in the upstream statement. The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  Two rational power series satisfying the A362733 differential equations and constant-term conditions yield diagonal coefficients obeying the 3r supercongruence for every odd prime.

## Sources and earlier formalizations

- Sarvesh Kapre. [Cubic supercongruences for an iterated diagonal exponential transform](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a362733.md). Formalizes.
- [OEIS A362733](https://oeis.org/A362733). Background.
- [Blanco Gómez’s proof](https://doi.org/10.5281/zenodo.23433600). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/statements/oeis-a362733.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a362733.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
