# A rainbow perfect matching on ten vertices with eight spanning colors

Suppose that in a simple graph on ten vertices every vertex meets an edge of each of eight colors. There exist five disjoint edges of distinct colors. A reduction to 42 cases and contradiction certificates establishes this finite case.

## Scope

The graph has ten vertices. The general question for arbitrary even order remains separate.

## Compared declarations

- [`RainbowTen.rainbow_perfect_matching_of_eight_spanning_colors`](RainbowTen.lean)  
  Ten vertices and eight spanning color classes force a rainbow perfect matching.

## Sources and earlier formalizations

- Sarvesh Kapre. [A rainbow perfect matching on ten vertices with eight spanning colors](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/rainbow-matching-ten/paper.pdf). Formalizes.
- Alex Ravsky. [Rainbow matching problem, MathOverflow 396913](https://mathoverflow.net/q/396913). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/rainbow-matching-ten). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://doi.org/10.5281/zenodo.25146806). Archived release of the earlier development. This registry edition uses Lean 4.36.0 and separate statement and proof modules.

## Authorship and checks

Sarvesh Kapre directed the study and reports reviewing the full mathematical argument. OpenAI Codex developed arguments, wrote Lean proofs and assisted with writing and porting. Earlier work is cited separately.

The author reports following and reviewing the mathematical argument. The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
