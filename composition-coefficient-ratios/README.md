# Consecutive coefficient ratios for a family of composition series

For the normalized composition equation with substitution αx² + βx³ and positive weights, let 0 < r < 1 satisfy αr + βr² = 1. The consecutive coefficient ratio tends to 1/r. The three specializations give the golden ratio, 2 and 1 + √2.

## Scope

The theorem requires the stated root and positive weights. Paul D. Hanna posed these three sequence questions. The results already occur together in the A251582 proof. CydeWeys used the argument for A251581.

## Compared declarations

- [`CompositionRatios.existsUnique_original_series`](CompositionSeries.lean)  
  The normalized composition equation determines a unique real power series.
- [`CompositionRatios.ratio_limit`](CompositionRatios.lean)  
  With positive weights and a root r in (0,1) of the normalized equation, consecutive coefficient ratios converge to the reciprocal of r.
- [`CompositionRatios.ratio_a251572`](CompositionOEIS.lean)  
  The limit for OEIS A251572 is the golden ratio.
- [`CompositionRatios.ratio_a251581`](CompositionOEIS.lean)  
  The limit for OEIS A251581 is two.
- [`CompositionRatios.ratio_a251582`](CompositionOEIS.lean)  
  The limit for OEIS A251582 is one plus the square root of two.

## Sources and earlier formalizations

- Sarvesh Kapre. [Consecutive coefficient ratios for a family of composition series](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/composition-coefficient-ratios/paper.pdf). Formalizes.
- [OEIS A251572](https://oeis.org/A251572). Background.
- [OEIS A251581](https://oeis.org/A251581). Background.
- [OEIS A251582](https://oeis.org/A251582). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/composition-coefficient-ratios). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/49090). Kapre’s A251582 development includes the general proof and all three limits.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/66455). CydeWeys applied this method to A251581.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
