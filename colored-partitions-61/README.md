# A sharpness counterexample for colored binary partitions

With 30 colors for unit parts and 15 for larger powers of two, the difference between the partition counts at 4n and n is divisible by 2 raised to 7 + ν₂(n) for every positive n. This rules out the proposed infinitely many sharp values in Conjecture 6.1.

## Scope

The comparison uses m = 15. The wider residue classes treated in the manuscript are outside these two targets.

## Compared declarations

- [`BinaryDilation.UlasZmija61.stronger_divisibility`](UlasZmija61.lean)  
  At color parameter fifteen, the difference gains an extra factor of two.
- [`BinaryDilation.UlasZmija61.conjecture_6_1_sharpness_false`](UlasZmija61.lean)  
  The proposed infinitely many sharp values cannot exist for every parameter of the form 4k+3.

## Sources and earlier formalizations

- Sarvesh Kapre. [Dilation congruences for colored binary partitions with extra unit colors](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/colored-partitions-61/paper.pdf). Formalizes.
- Maciej Ulas, Błażej Żmija. [Colored partitions, Conjecture 6.1](https://doi.org/10.1007/s11139-020-00256-z). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/colored-partitions-61). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://doi.org/10.5281/zenodo.25146689). Archived release of the earlier development. This registry edition uses Lean 4.36.0 and separate statement and proof modules.

## Authorship and checks

Sarvesh Kapre directed the study and reports reviewing the full mathematical argument. OpenAI Codex developed arguments, wrote Lean proofs and assisted with writing and porting. Earlier work is cited separately.

The author reports following and reviewing the mathematical argument. The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
