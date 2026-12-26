# Two exact circuit sizes for singleton and pair promises

For a promise input containing one or two marked positions, accept precisely the singletons 0 and 1 and the pair {0, 2}. With AND, OR and NOT gates of fan-in at most two, the exact minimum is seven gates on five positions and eight on six.

## Scope

The submitted work formalizes both lower bounds and verifies the two supplied constructions. The five-input minimum was reported independently in the earlier public discussion. Both upper-bound gate lists are credited to their respective desk problems. No condition is imposed outside the promise.

## Compared declarations

- [`Mask69.no_six`](Refutation.lean)  
  No circuit of six or fewer gates realizes the required table on five singletons and their pairs.
- [`FivePointMask69.seven_suffice`](SevenGates.lean)  
  Seven gates suffice for the same five-input table.
- [`SixPointMask133.no_seven`](SixPoints.lean)  
  No circuit with at most seven gates realizes the six-input extension.
- [`SixPointMask133.eight_suffice`](SixPoints.lean)  
  Eight gates suffice for the six-input extension.

## Sources and earlier formalizations

- Sarvesh Kapre. [Two exact circuit sizes for singleton and pair promises](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-guide-mask-69.md). Formalizes.
- [Research guide for Two exact circuit sizes for singleton and pair promises](https://sarveshkapre.com/projects/p-vs-np/a-seven-gate-certificate/). Formalizes.
- [Original problem for Two exact circuit sizes for singleton and pair promises](https://pequalnp.com/desk/row?gap=L-meta-23714). Background.
- [Public result for Two exact circuit sizes for singleton and pair promises](https://github.com/open-goat/pequalnp-proofs/discussions/33097#discussioncomment-19931756). Formalizes.
- [Prior independent results for the five-input minimum](https://github.com/open-goat/pequalnp-proofs/discussions/33097#discussioncomment-19932662). Background.
- [Six-input promise problem](https://pequalnp.com/desk/row?gap=L-meta-24241). Formalizes.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/finite-certificates/mask-69/Refutation.lean). The original development at its public commit. This port includes the local imports used by the proofs, introduces Lean module headers and extracts independent theorem statements.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/blob/e6bfe1a56efc768d244627b78f175b18de1acd6f/lean/PEqualNP/MetaComplexity/Helpers/Elim.lean). The gate elimination adapts the PEqualNP Shannon, Support and Elim arguments. Both upper-bound gate lists come from the desk.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/finite-certificates/mask-69/SixPoints.lean). The six-input reduction and verification of the supplied construction.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
