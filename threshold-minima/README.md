# Four ten-gate minima for six-input functions

Four explicit Boolean truth tables on six variables have circuit size ten over AND, OR and NOT gates of fan-in at most two. Both the ten-gate constructions and the exclusions of smaller circuits quantify over the full truth tables.

## Scope

These are four individual size certificates. Inputs are free. The restriction proofs use the PEqualNP support, gate elimination, parity and permutation arguments. No broader optimality classification is claimed.

## Compared declarations

- [`PEqualNP.Outside.V_meta_76925__k10`](Instances/V_meta_76925__k10.lean)  
  A ten-gate minimum for L-meta-76925
- [`PEqualNP.Outside.V_meta_77011__k10`](Instances/V_meta_77011__k10.lean)  
  A ten-gate minimum for L-meta-77011
- [`PEqualNP.Outside.V_meta_77233__k10`](Instances/V_meta_77233__k10.lean)  
  A ten-gate minimum for L-meta-77233
- [`PEqualNP.Outside.V_meta_77401__k10`](Instances/V_meta_77401__k10.lean)  
  A ten-gate minimum for L-meta-77401

## Sources and earlier formalizations

- Sarvesh Kapre. [A ten-gate minimum for L-meta-76925](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-l-meta-76925.md). Formalizes.
- [PEqualNP question l-meta-76925](https://pequalnp.com/desk/row?gap=L-meta-76925). Background.
- Sarvesh Kapre. [A ten-gate minimum for L-meta-77011](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-l-meta-77011.md). Formalizes.
- [PEqualNP question l-meta-77011](https://pequalnp.com/desk/row?gap=L-meta-77011). Background.
- Sarvesh Kapre. [A ten-gate minimum for L-meta-77233](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-l-meta-77233.md). Formalizes.
- [PEqualNP question l-meta-77233](https://pequalnp.com/desk/row?gap=L-meta-77233). Background.
- Sarvesh Kapre. [A ten-gate minimum for L-meta-77401](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-l-meta-77401.md). Formalizes.
- [PEqualNP question l-meta-77401](https://pequalnp.com/desk/row?gap=L-meta-77401). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/18607a18ccdd5a9001a0a794dcc89a08510e33eb/lean/PEqualNP/Outside/V_meta_76925__k10.lean). Earlier submitted proof of PEqualNP.Outside.V_meta_76925__k10. The comparison preserves the theorem statement. Source catalog status is merged proof.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/a956e680677a01c03335bbad24f6fb0b595bd398/lean/PEqualNP/Outside/V_meta_77011__k10.lean). Earlier submitted proof of PEqualNP.Outside.V_meta_77011__k10. The comparison preserves the theorem statement. Source catalog status is merged proof.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/cb8390edc32d90cd10cb5a5edc62202baab0ea51/lean/PEqualNP/Outside/V_meta_77233__k10.lean). Earlier submitted proof of PEqualNP.Outside.V_meta_77233__k10. The comparison preserves the theorem statement. Source catalog status is merged proof.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/82b20537fcc0dc6e15dfa6a36eda2352c27f5d74/lean/PEqualNP/Outside/V_meta_77401__k10.lean). Earlier submitted proof of PEqualNP.Outside.V_meta_77401__k10. The comparison preserves the theorem statement. Source catalog status is merged proof.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/pull/11274). Earlier PEqualNP proof method credited in the original submission.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/pull/16139). Earlier PEqualNP proof method credited in the original submission.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/7334cc4b8c855bd7974c231dfee77b166850b7d6/lean/PEqualNP/Defs). Circuit definitions extracted from the upstream Apache-licensed model.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/18607a18ccdd5a9001a0a794dcc89a08510e33eb/lean/PEqualNP/MetaComplexity/Helpers/Shannon.lean). The helper definitions for legal gates and evaluating wire lists match the same source blob in all four original commits.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
