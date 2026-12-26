# Continued fractions at distance records for √2

Among the positive integers x that set successive distance records from √2 + √x to the nearest integer, the induced rational approximations attain every continued-fraction convergent of √2 after the initial 1.

## Scope

The target is the precise convergent assertion conjectured by Robert Israel. It omits an informal approximation-quality claim. The original formal statement credits max-otc. The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  Among the positive integers x that set successive distance records from √2 + √x to the nearest integer, the induced rational approximations attain every continued-fraction convergent of √2 after the initial 1.

## Sources and earlier formalizations

- Sarvesh Kapre. [Continued fractions at distance records for √2](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a309815.md). Formalizes.
- [OEIS A309815](https://oeis.org/A309815). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/7db0ddf9b54721b52481c1b08cf6a144374c082b/statements/oeis-a309815.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/7db0ddf9b54721b52481c1b08cf6a144374c082b/proofs/oeis-a309815.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
