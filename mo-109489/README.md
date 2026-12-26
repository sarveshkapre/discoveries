# A well-covered induced extension preserving the independence number

A finite graph admits an induced well-covered extension of unchanged independence number. Every added vertex has an independent neighborhood in the complement, measured in the extended graph. The construction reduces the remaining capacity question to the addition of one vertex.

## Scope

Kapre’s reduction constructs an extension preserving the independence number. yuka30240 refuted the stronger formal requirement of simultaneous capacity preservation. The capacity comparison here is conditional.  
[Left to Solve](https://lefttosolve.com/p/mo-109489) · [First step](https://lefttosolve.com/p/mo-109489.R1.H1) · [Capacity step](https://lefttosolve.com/p/mo-109489.R1.H2) · [Formal refutation](https://lefttosolve.com/r/98062#proofs/mo-109489.lean)

The graph construction and capacity monotonicity are unconditional. The implication for Shannon capacity assumes a separate one-vertex inequality. Equality of the capacities in Tobias Fritz’s question is outside the unconditional results.

## Compared declarations

- [`OMA.R_mo_109489_R1.capacity_mono`](Reduction.lean)  
  A homomorphism of complements implies monotonicity of the Shannon capacity.
- [`Completion.construction`](Completion.lean)  
  A finite graph has an induced well-covered extension, preserving independence number and satisfying the added-vertex condition.
- [`CoveredComparison.remaining`](Join.lean)  
  Equality of capacities follows from the additional single-vertex hypothesis H2.

## Sources and earlier formalizations

- Tobias Fritz. [MathOverflow 109489](https://mathoverflow.net/questions/109489). Formalizes.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/statements/mo-109489.lean). The formal statement uses the strong-power definition by @sjortiz.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/191713). The underlying submission by Sarvesh Kapre. The comparison selects the results stated here and makes no assumption of acceptance.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/70017a3ac9f4d7458e29f8ce0c864835e0475144/proofs/mo-109489.R1.H1.lean). Source of the Lean declarations in mo-109489.R1.H1.lean. Adaptations separate the proved results and the remaining hypotheses and convert imports to Lean 4.36 modules.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/70017a3ac9f4d7458e29f8ce0c864835e0475144/reductions/mo-109489.R1.lean). Source of the Lean declarations in mo-109489.R1.lean. Adaptations separate the proved results and the remaining hypotheses and convert imports to Lean 4.36 modules.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
