# Unbounded valuations and nonregularity for colored senary partitions

Count partitions into powers of six, with six colors for units and five for larger parts. The powers of six dividing the counts have unbounded exponents. The sequence of exponents is not 6-regular, as the integer span of its 6-kernel is not finitely generated.

## Scope

Both statements concern base six and color parameter one. They leave the other parameter choices open.

## Compared declarations

- [`CompositePartitions.baseSixOne_valuation_unbounded`](ModularIteration.lean)  
  At base six and parameter one, the exponents of six dividing the counts are unbounded.
- [`CompositePartitions.baseSixOne_valuation_not_regular`](Regularity.lean)  
  The integer span of the base-six kernel of these exponents is not finitely generated.

## Sources and earlier formalizations

- Sarvesh Kapre. [Unbounded valuations and nonregularity for a colored senary partition sequence](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/colored-partitions-68/paper.pdf). Formalizes.
- Maciej Ulas, Błażej Żmija. [Colored partitions, Conjecture 6.8](https://doi.org/10.1007/s11139-020-00256-z). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/colored-partitions-68). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://doi.org/10.5281/zenodo.25146754). Archived release of the earlier development. This registry edition uses Lean 4.36.0 and separate statement and proof modules.

## Authorship and checks

Sarvesh Kapre directed the study and reports reviewing the full mathematical argument. OpenAI Codex developed arguments, wrote Lean proofs and assisted with writing and porting. Earlier work is cited separately.

The author reports following and reviewing the mathematical argument. The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
