# A finite test for one-step colored partition congruences

For an odd prime p, positive color parameter m and precision K ≥ 1, a dilation congruence modulo pᴷ holds at every positive index exactly when it holds through (p − 1)(K − 1). At this precision the answer depends only on m modulo p raised to K − 1.

## Scope

The targets include the criterion for the printed exponent of Problem 6.3 and its failure at p = 5, m = 24 and k = 5. The explanation of the numerical table uses a separate written argument.

## Compared declarations

- [`CompositePartitions.primeDilation_congruence_iff_prefix`](FiniteClassification.lean)  
  A bounded prefix decides the full prime-power dilation congruence.
- [`CompositePartitions.primeDilation_congruence_iff_colorResidue`](FiniteClassification.lean)  
  For positive precision it suffices to test a residue of the color parameter.
- [`CompositePartitions.ulasZmija_problem63`](FiniteClassification.lean)  
  The printed exponent in Problem 6.3 yields a finite binomial criterion.
- [`CompositePartitions.printedExponent_example_fails`](FiniteClassification.lean)  
  At p = 5 and m = 24 the printed precision with k = 5 fails.

## Sources and earlier formalizations

- Sarvesh Kapre. [Classifying one-step congruences for colored partitions](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/colored-partitions-63/paper.pdf). Formalizes.
- Maciej Ulas, Błażej Żmija. [Colored partitions, Problem 6.3](https://doi.org/10.1007/s11139-020-00256-z). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/colored-partitions-63). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://doi.org/10.5281/zenodo.25146727). Archived release of the earlier development. This registry edition uses Lean 4.36.0 and separate statement and proof modules.

## Authorship and checks

Sarvesh Kapre directed the study and reports reviewing the full mathematical argument. OpenAI Codex developed arguments, wrote Lean proofs and assisted with writing and porting. Earlier work is cited separately.

The author reports following and reviewing the mathematical argument. The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
