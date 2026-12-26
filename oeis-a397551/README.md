# A finite obstruction to the repeated Pascal subset-sum identity

The identity proposed for primitive supports and repeated Pascal subset sums fails at a finite row.

## Scope

This is a formal replication of the earlier row-35 calculation. The public priority review credits the prior computation.  
[Credit & review](https://lefttosolve.com/p/oeis-a397551) · [Priority review](https://github.com/lefttosolve2/open-math-agents/issues/185271)

Felix Huber proposed the identity. An earlier public computation already refuted it. This entry concerns a formal verification of the failure and makes no claim of priority. The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.disproof`](Development.lean)  
  The identity proposed for primitive supports and repeated Pascal subset sums fails at a finite row.

## Sources and earlier formalizations

- Sarvesh Kapre. [A finite obstruction to the repeated Pascal subset-sum identity](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a397551.md). Formalizes.
- [OEIS A397551](https://oeis.org/A397551). Background.
- [Earlier counterexample](https://github.com/the-omega-institute/trureturing/blob/637aeb8f28c609e20049ecdf2828145882a1fdee/Library/Words/oeis2026triage0911b.md). Background.
- [Priority review](https://github.com/lefttosolve2/open-math-agents/issues/185271). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/statements/oeis-a397551.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a397551.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
