# Sharp orders for three-quarters circulant digraphs

From zero in a cyclic group take two steps with integer coefficients of total absolute value at most k, excluding pairs of strictly negative coefficients. For every positive integer k the largest order covered is ⌊(9k² + 22k + 9)/8⌋. The proposed even-radius families attain it.

## Scope

The targets cover the sharp extremum and the even-radius constructions. The paper gives a separate written classification of all extremizers.

## Compared declarations

- [`ThreeQuarter.exact_maximum_all`](SectorFinal.lean)  
  The explicit steps realize the maximum order at every positive radius.
- [`ThreeQuarter.conjecture_2_3`](SectorFinal.lean)  
  Both even-radius families of Dalfó, Fiol and Reyes attain the upper bound.

## Sources and earlier formalizations

- Sarvesh Kapre. [Sharp orders for three-quarters circulant digraphs](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/three-sector-circulants/paper.pdf). Formalizes.
- Dalfó, Fiol, Reyes. [Three-quarters circulants, Conjecture 2.3](https://arxiv.org/abs/2609.33718). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/three-sector-circulants). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://doi.org/10.5281/zenodo.25146625). Archived release of the earlier development. This registry edition uses Lean 4.36.0 and separate statement and proof modules.

## Authorship and checks

Sarvesh Kapre directed the study and reports reviewing the full mathematical argument. OpenAI Codex developed arguments, wrote Lean proofs and assisted with writing and porting. Earlier work is cited separately.

The author reports following and reviewing the mathematical argument. The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
