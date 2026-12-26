# Supercongruences for an Apéry diagonal

For primes p at least five the first diagonal step has cubic divisibility, while the general scaling differences have the stated quadratic prime-power divisibility.

## Scope

The declared prime range in all three clauses starts at five. The background Apéry congruences include earlier work by Beukers and Straub. The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  For primes p at least five the first diagonal step has cubic divisibility, while the general scaling differences have the stated quadratic prime-power divisibility.

## Sources and earlier formalizations

- Sarvesh Kapre. [Supercongruences for an Apéry diagonal](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a362723.md). Formalizes.
- [OEIS A362723](https://oeis.org/A362723). Background.
- [Beukers](https://doi.org/10.1016/0022-314X(85)90047-2). Background.
- [Straub](https://arxiv.org/abs/1401.0854). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/statements/oeis-a362723.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/36bfa0604745d05130739cef52287738a2a38a33/proofs/oeis-a362723.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a362723.lean). A later upstream version differs from the original. This comparison uses Sarvesh Kapre’s submitted proof against the pinned upstream statement.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
