# A finite equivalence test for signed forbidden patterns

A signed graph pattern prescribes edges and nonedges and may leave pairs free. Two finite lists define the same avoidance class on arbitrary simple graphs exactly when they agree on graphs no larger than the largest pattern. Minimal induced obstructions give a canonical test.

## Scope

The deletion and strict-completion rules can leave distinct terminal lists. A two-vertex example rules out uniqueness for these rules. No efficiency bound for enumerating all completions is asserted.

## Compared declarations

- [`ForbiddenPatterns.finite_criterion`](ForbiddenPatterns.lean)  
  Two finite systems agree everywhere exactly when they agree through the largest pattern order.
- [`ForbiddenPatterns.inclusion_criterion`](ForbiddenPatterns.lean)  
  Inclusion is determined by completions of the patterns on the conclusion side.
- [`ForbiddenPatterns.canonical_criterion`](ForbiddenPatterns.lean)  
  Equivalence is characterized by equality of minimal induced obstructions.
- [`ForbiddenPatterns.noncanonical`](ForbiddenPatterns.lean)  
  Distinct irreducible systems can describe the same class.
- [`ForbiddenPatterns.wildcard_irreducible`](ForbiddenPatterns.lean)  
  The wildcard system is terminal.
- [`ForbiddenPatterns.specified_irreducible`](ForbiddenPatterns.lean)  
  The edge and nonedge system is terminal.
- [`ForbiddenPatterns.deletion_not_confluent`](ForbiddenPatterns.lean)  
  The three-pattern system admits deletions leading to both terminal systems.

## Sources and earlier formalizations

- Sarvesh Kapre. [A finite equivalence test for signed forbidden patterns](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/signed-forbidden-patterns/paper.pdf). Formalizes.
- bailandiMO. [Equivalence of forbidden patterns, MathOverflow 514947](https://mathoverflow.net/q/514947). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/signed-forbidden-patterns). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://doi.org/10.5281/zenodo.25146840). Archived release of the earlier development. This registry edition uses Lean 4.36.0 and separate statement and proof modules.

## Authorship and checks

Sarvesh Kapre directed the study and reports reviewing the full mathematical argument. OpenAI Codex developed arguments, wrote Lean proofs and assisted with writing and porting. Earlier work is cited separately.

The author reports following and reviewing the mathematical argument. The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
