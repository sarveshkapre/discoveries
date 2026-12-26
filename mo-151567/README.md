# Symmetry orders for binary Golay generators

For a binary generator with linearly independent rows, the number of preserving permutation pairs and the frequencies of basis orders admit counting formulas. For the length-23 Golay generator the orders 20, 60 and 660 occur with probabilities 957/1292, 2137/9044 and 52/2261. All other orders have probability zero.

## Scope

This package checks Kapre’s Golay calculation. Left to Solve credits AlexxRussell with the general formula for matrix order counts.  
[Left to Solve](https://lefttosolve.com/p/mo-151567) · [Lean proof](https://lefttosolve.com/r/18764#proofs/mo-151567.lean)

The random experiment uses all permutations of the 23 coordinates, including those whose first twelve columns are dependent. The theorem concerns the exact distribution in the rank-increase formulation of Miller’s experiment.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  For a binary generator with linearly independent rows, the number of preserving permutation pairs and the frequencies of basis orders admit counting formulas. For the length-23 Golay generator the orders 20, 60 and 660 occur with probabilities 957/1292, 2137/9044 and 52/2261. All other orders have probability zero.

## Sources and earlier formalizations

- Sarvesh Kapre. [Symmetry orders for binary Golay generators](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-mo-151567.md). Formalizes.
- Victor S. Miller. [Certain subgroup of automorphism groups of binary codes](https://mathoverflow.net/questions/151567). Formalizes.
- [Earlier Lean work](https://github.com/sarveshkapre/open-math-agents/blob/70017a3ac9f4d7458e29f8ce0c864835e0475144/statements/mo-151567.lean). The proposition is reproduced with its definitions and no placeholder proof.
- [Earlier Lean work](https://github.com/sarveshkapre/open-math-agents/blob/70017a3ac9f4d7458e29f8ce0c864835e0475144/proofs/mo-151567.lean). Port of the submitted proof by Sarvesh Kapre, with AI assistance.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/191713). The submission and its review history. No upstream acceptance is claimed.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/mo-151567.lean). A different proof file is present in the upstream repository. This comparison uses the submitted version.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
