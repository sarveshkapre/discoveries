# Periodic recurrences for Cloitre’s floor equation

The increasing enumeration of positive solutions of Cloitre’s floor equation satisfies affine recurrences of every prescribed order at least two for any nonsquare integer parameter m ≥ 2. A common period works for the rational coefficients, including when the order is m.

## Scope

The coefficient on the oldest term is nonzero. No minimality or constant-coefficient assertion is made. Benoit Cloitre posed the question and caa1982 gave the earlier fixed-case formulas for m = 5.

## Compared declarations

- [`Cloitre.periodic_all_orders`](Recurrence.lean)  
  For every nonsquare parameter at least two, one sorted enumeration and period work for all affine recurrence orders at least two.
- [`Cloitre.periodic_order_m`](Recurrence.lean)  
  In particular the recurrence can have order equal to the parameter, with a nonzero oldest coefficient.

## Sources and earlier formalizations

- Sarvesh Kapre. [Periodic recurrences for Cloitre’s floor equation](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/cloitre-floor-recurrences/paper.pdf). Formalizes.
- [OEIS A081097](https://oeis.org/A081097). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/cloitre-floor-recurrences). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/76426). Earlier fixed case m = 5 by caa1982.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
