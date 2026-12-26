# Hanna’s inverse-power triangle ratio

The ratio of successive terms of the sequence obtained by summing the rows of the inverse power triangle at successive arguments and taking floors tends to exp(1/e).

## Scope

The forward substitution and floor convention match the A107055 statement. Index zero corresponds to OEIS index one. Paul Hanna proposed the limit. The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  The ratio of successive terms of the sequence obtained by summing the rows of the inverse power triangle at successive arguments and taking floors tends to exp(1/e).

## Sources and earlier formalizations

- Sarvesh Kapre. [Hanna’s inverse-power triangle ratio](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a107055.md). Formalizes.
- [OEIS A107055](https://oeis.org/A107055). Background.
- [OEIS A079901](https://oeis.org/A079901). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/1cbc4d77a55d05715768407ee0aa87f3410ddfff/statements/oeis-a107055.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/1cbc4d77a55d05715768407ee0aa87f3410ddfff/proofs/oeis-a107055.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
