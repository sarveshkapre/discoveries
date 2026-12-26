# Two Catalan valuation formulas for A186997

For the formal generating series of A186997, the powers of two dividing the odd and even coefficients admit separate formulas in terms of Catalan valuations.

## Scope

This is a formalization of a known result. Peter Bala proposed the formulas and Kolin Huang proved them by Lagrange inversion.

This formalizes a known result. Peter Bala proposed the formulas, and Kolin Huang supplied a prior proof by Lagrange inversion. The even clause starts at index four.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  For the formal generating series of A186997, the powers of two dividing the odd and even coefficients admit separate formulas in terms of Catalan valuations.

## Sources and earlier formalizations

- Sarvesh Kapre. [Two Catalan valuation formulas for A186997](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a186997.md). Formalizes.
- [OEIS A186997](https://oeis.org/A186997). Background.
- [Huang’s prior proof](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/oeis-A186997/PROOF.md). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/statements/oeis-a186997.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a186997.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
