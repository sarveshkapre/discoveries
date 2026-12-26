# Divisor counts along nondecreasing subsequences

For the divisor-count sequence on the integers from 1 through 10ⁿ, the maximum length of a nondecreasing subsequence divided by 10ⁿ cannot converge to a nonzero constant.

## Scope

The proof derives convergence to zero. The recorded comparison is the negation of the proposed nonzero limit along powers of ten. Sudharsan Rajendiran is credited in the formal statement. The proof adapts the Erdős–Kac development by Runming He, whose upstream team used FolioCert Prove and Claude Opus 5.5. The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.disproof`](Development.lean)  
  For the divisor-count sequence on the integers from 1 through 10ⁿ, the maximum length of a nondecreasing subsequence divided by 10ⁿ cannot converge to a nonzero constant.

## Sources and earlier formalizations

- Sarvesh Kapre. [Divisor counts along nondecreasing subsequences](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a365485.md). Formalizes.
- [OEIS A365485](https://oeis.org/A365485). Background.
- [OEIS A365399](https://oeis.org/A365399). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/90795c85f33935bad769df7ead826dd10ae52243/statements/oeis-a365485.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/90795c85f33935bad769df7ead826dd10ae52243/proofs/oeis-a365485.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.
- [Earlier Lean work](https://github.com/HeRunming/erdos-kac-lean/tree/60a2004452b6610ea69302b31bf66bd8365ff60e). Runming He’s Erdős–Kac development supplies the probabilistic input. The license and original credits remain in Development.lean.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
