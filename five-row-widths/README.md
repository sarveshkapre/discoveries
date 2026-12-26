# Widths that permit a three-versus-four sharing gap with five rows

A five-row board admits a circuit of minimum cost three and formula minimum four exactly when its width is at least seven. Requiring all column neighbourhoods to be distinct changes this to the interval from seven through twenty-two.

## Scope

These are existence results for each width in the star model. They build on the earlier five-by-six classification and the quadrangle of pjscruggs.

## Compared declarations

- [`PEqualNP.FiveRows.AllWidths`](PEqualNP/FiveRows/AllWidths.lean)  
  A five-row board of width n exhibiting the exact three-versus-four cost gap exists if and only if n is at least seven.
- [`PEqualNP.FiveRows.DistinctWidths`](PEqualNP/FiveRows/DistinctWidths.lean)  
  With distinct column sets, the same exact gap can occur precisely for widths seven through twenty-two.

## Sources and earlier formalizations

- Sarvesh Kapre. [Widths that permit a three-versus-four sharing gap with five rows](https://github.com/sarveshkapre/pequalnp-proofs/tree/f34365b412bd7952c3c026971c16ec8b72061f2e/lean/PEqualNP/FiveRows). Formalizes.
- pjscruggs. [Star model, quadrangle and rank bounds](https://github.com/open-goat/pequalnp-proofs/discussions/19729). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/f34365b412bd7952c3c026971c16ec8b72061f2e/lean/PEqualNP/FiveRows). Adaptation of the cited proof revision to the Lean module system. The challenge selects the original standalone statements.
- [Earlier Lean work](https://github.com/pjscruggs/pequalnp-proofs/blob/7da7d81614b93ea808c11ac27f27136942fec385/notes/star-intersection-atlas/TwoIntersections.lean). The two-gate classification is due to pjscruggs.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/a4cb83d5c019ce69715de84fbeece5a6b8b62579/lean/PEqualNP/Atlas56/FullClassification.lean). The twenty-four shared sources match the five-by-six formalization byte for byte. The targets here concern all widths.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
