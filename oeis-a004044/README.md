# An affine-slice lower bound for ternary covering codes

At lengths n satisfying 2n = 3^m + 1 for positive m at most n, a ternary radius-one covering code contained in a fiber of a surjective additive map to the ternary field has at least 3^(n − m) words. The proof first bounds a sumset cover by its smallest error fiber.

## Scope

The original reduction was closed without merging. The selected proof covers only the affine case, using a ball-size lemma adapted from ZedingZhang.

Only the affine case of Thomas Ordowski’s problem is compared. The theorem is formulated over ZMod 3. The full-span problem and the proposed further reductions are excluded. The ball-size lemma was adapted from @ZedingZhang.

## Compared declarations

- [`OMA.R_oeis_a004044_R2.surjective_slice`](Slicing.lean)  
  The smallest error fiber gives a lower bound for covers with centers in one fiber of a surjective homomorphism.
- [`OMA.R_oeis_a004044_R2.affine_lower`](Slicing.lean)  
  A ternary radius-one cover supported on an affine hyperplane has the conjectured lower bound for its size.

## Sources and earlier formalizations

- Thomas Ordowski. [OEIS A004044](https://oeis.org/A004044). Formalizes.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/statements/oeis-a004044.lean). The problem was formalized by @mbilenko03. This extract keeps the slice argument from a closed proposal and includes the prior ball-size lemma with its original attribution.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/189954). The underlying submission by Sarvesh Kapre. The comparison selects the results stated here and makes no assumption of acceptance.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/803f84edc22fcabe31327beb7022b37aded608bb/reductions/oeis-a004044.R2.lean). Source of the Lean declarations in oeis-a004044.R2.lean. Adaptations separate the proved results and the remaining hypotheses and convert imports to Lean 4.36 modules.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/9141). Earlier reduction by @ZedingZhang providing the ball-size lemma.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
