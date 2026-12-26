# Supercongruences for the odd coefficients of an Apéry transform

For the odd coefficients defined in A362722, prime-power scaling gives divisibility by p raised to 2r for odd primes, with one extra power at successive pure powers of primes at least five.

## Scope

The three divisibility clauses use rational coefficients and integer witnesses. The underlying Apéry congruences are due to earlier work including Beukers and Straub. The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  For the odd coefficients defined in A362722, prime-power scaling gives divisibility by p raised to 2r for odd primes, with one extra power at successive pure powers of primes at least five.

## Sources and earlier formalizations

- Sarvesh Kapre. [Supercongruences for the odd coefficients of an Apéry transform](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a362722.md). Formalizes.
- [OEIS A362722](https://oeis.org/A362722). Background.
- [Beukers](https://doi.org/10.1016/0022-314X(85)90047-2). Background.
- [Straub](https://arxiv.org/abs/1401.0854). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/statements/oeis-a362722.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a362722.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
