# A Wolstenholme-prime obstruction to a colored partition valuation conjecture

For the Ulas and Żmija colored partition sequence at p = 16843, parameter one and index one, the dilation difference is divisible by p⁴. The prediction of exactly three factors of p therefore fails, even with the exceptional color class excluded.

## Scope

This is a counterexample to Conjecture 6.2. The formula in the paper for the leading residue at all primes at least five is separate.

## Compared declarations

- [`BinaryDilation.UlasZmija62.conjecture_6_2_false`](UlasZmija62.lean)  
  The proposed valuation formula fails even after excluding color parameters congruent to minus one.

## Sources and earlier formalizations

- Sarvesh Kapre. [A Wolstenholme-prime obstruction to a colored partition valuation conjecture](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/colored-partitions-62/paper.pdf). Formalizes.
- Maciej Ulas, Błażej Żmija. [Colored partitions, Conjecture 6.2](https://doi.org/10.1007/s11139-020-00256-z). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/colored-partitions-62). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://doi.org/10.5281/zenodo.25146707). Archived release of the earlier development. This registry edition uses Lean 4.36.0 and separate statement and proof modules.

## Authorship and checks

Sarvesh Kapre directed the study and reports reviewing the full mathematical argument. OpenAI Codex developed arguments, wrote Lean proofs and assisted with writing and porting. Earlier work is cited separately.

The author reports following and reviewing the mathematical argument. The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
