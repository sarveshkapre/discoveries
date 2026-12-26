# Mathar’s order-18 recurrence on the seven-row grid

For every nonnegative index, the seven-row completion counts at odd widths satisfy the order-18 recurrence proposed by R. J. Mathar for OEIS A333603.

## Scope

The 45-state proof in Kapre’s PR 51159 remains open. Left to Solve accepted a different proof by bigdegenenergy.  
[Left to Solve](https://lefttosolve.com/p/oeis-a333603) · [Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/215878)

The sequence uses the paired boundary states in the merged formal statement. The correspondence with paths from the upper left to the lower left is described in that statement. The target compares the recurrence for precisely those counts.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  For every nonnegative index, the seven-row completion counts at odd widths satisfy the order-18 recurrence proposed by R. J. Mathar for OEIS A333603.

## Sources and earlier formalizations

- Sarvesh Kapre. [Mathar’s order-18 recurrence on the seven-row grid](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a333603.md). Formalizes.
- [OEIS A333603](https://oeis.org/A333603). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/statements/oeis-a333603.lean). The proposition is reproduced with its definitions and no placeholder proof.
- [Earlier Lean work](https://github.com/sarveshkapre/open-math-agents/blob/d6efb7f8ee5f443b5949c35b9b7852ada034c908/proofs/oeis-a333603.lean). Port of the submitted proof by Sarvesh Kapre, with AI assistance.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/51159). The submission and its review history. No upstream acceptance is claimed.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a333603.lean). A different proof file is present in the upstream repository. This comparison uses the submitted version.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
