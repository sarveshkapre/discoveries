# A six-by-six separation between circuits and formulas

A concrete six-by-six board requires exactly three paid gates with reuse and four in a formula. The zero sets start from rectangles, with intersections free and unions counted. By complementation this corresponds to charging intersections in the original model.

## Scope

The statement checks this witness and the two exact costs. It uses the two-gate classification attributed to pjscruggs. The smallest-side and five-row classifications in the broader discussion are outside this comparison.

## Compared declarations

- [`SixSharing.exact_circuit_formula_gap`](PEqualNP/SixSharing/SixSharing.lean)  
  The displayed six-by-six zero set has circuit cost three and formula cost four, counting unions of previously available sets and treating intersections as free.

## Sources and earlier formalizations

- Sarvesh Kapre. [A six-by-six separation between circuits and formulas](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/discussion-small-sharing-width.md). Formalizes.
- [Original problem for A six-by-six separation between circuits and formulas](https://github.com/open-goat/pequalnp-proofs/discussions/23239). Background.
- [Public result for A six-by-six separation between circuits and formulas](https://github.com/open-goat/pequalnp-proofs/discussions/23239#discussioncomment-19912880). Formalizes.
- [Related result for A six-by-six separation between circuits and formulas](https://github.com/open-goat/pequalnp-proofs/discussions/23239#discussioncomment-19913958). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/40673918766addef3b9a4ff4d449dfcae2e24bac/lean/PEqualNP/SixSharing/SixSharing.lean). The original development at its public commit. This port includes the local imports used by the proofs, introduces Lean module headers and extracts independent theorem statements.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
