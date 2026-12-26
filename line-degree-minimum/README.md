# A restricted circuit minimum for punctured plane incidence

A two-output monotone circuit on twelve points and thirteen lines needs exactly 62 gates when the line-degree at both designated wires is at most one. The main output detects a selected incidence. When that output is false, the second must report whether any of four distinguished lines is selected.

## Scope

The lower bound uses the credited full-plane result and two-gate reattachment. It applies only to the stated degree restriction. A general 61-gate circuit is outside this claim.

## Compared declarations

- [`PuncturedPlane.exact_linear_minimum`](L_meta_2216_partial.lean)  
  With line-degree at most one on each designated wire, the minimum gate count for this two-output problem is 62.

## Sources and earlier formalizations

- Sarvesh Kapre. [A restricted circuit minimum for punctured plane incidence](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-guide-restricted-point-line.md). Formalizes.
- [Research guide for A restricted circuit minimum for punctured plane incidence](https://sarveshkapre.com/projects/p-vs-np/one-missed-input/). Formalizes.
- [Original problem for A restricted circuit minimum for punctured plane incidence](https://pequalnp.com/desk/row?gap=L-meta-2216). Background.
- [Public result for A restricted circuit minimum for punctured plane incidence](https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19905587). Formalizes.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/7334cc4b8c855bd7974c231dfee77b166850b7d6/research/L-meta-2216/L_meta_2216_partial.lean). The original development at its public commit. This port includes the local imports used by the proofs, introduces Lean module headers and extracts independent theorem statements.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/7334cc4b8c855bd7974c231dfee77b166850b7d6/lean/PEqualNP/Outside/L_meta_2420.lean). Upstream full-plane lower bound, used in the reduction and included in the proof tree. The reattachment follows the earlier R_meta_650_517 and L_meta_2217 arguments.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
