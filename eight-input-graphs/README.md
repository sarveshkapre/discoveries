# Removing a single inversion from two eight-input edge predicates

For two explicit graphs on eight vertices, every fan-in-two circuit for the edge predicate using at most one NOT gate has an AND and OR replacement with at most as many gates.

## Scope

The predicate detects whether the chosen vertices contain an edge. The restriction limits the total number of NOT gates. These statements use the inversion checker of ChihweiLHBird and earlier witness constructions including RobinAllenson’s.

## Compared declarations

- [`PEqualNP.Outside.L_meta_52186`](Instances/L_meta_52186.lean)  
  At most one NOT gate can be removed without increasing circuit size for this graph.
- [`PEqualNP.Outside.L_meta_60215`](Instances/L_meta_60215.lean)  
  At most one NOT gate can be removed without increasing circuit size for this graph.

## Sources and earlier formalizations

- Sarvesh Kapre. [A monotone circuit for the graph in L-meta-52186](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-l-meta-52186.md). Formalizes.
- [PEqualNP question l-meta-52186](https://pequalnp.com/desk/row?gap=L-meta-52186). Background.
- Sarvesh Kapre. [A monotone circuit for the graph in L-meta-60215](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-l-meta-60215.md). Formalizes.
- [PEqualNP question l-meta-60215](https://pequalnp.com/desk/row?gap=L-meta-60215). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/4a9f043862028a7dcbbceb6b7718b7b364d0763b/lean/PEqualNP/Outside/L_meta_52186.lean). Earlier submitted proof of PEqualNP.Outside.L_meta_52186. The comparison preserves the theorem statement. Source catalog status is merged proof.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/b394d647ade8f2b77d231a93c77ddae155c20669/lean/PEqualNP/Outside/L_meta_60215.lean). Earlier submitted proof of PEqualNP.Outside.L_meta_60215. The comparison preserves the theorem statement. Source catalog status is merged proof.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/pull/56482). Earlier PEqualNP proof method credited in the original submission.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/pull/56524). Earlier PEqualNP proof method credited in the original submission.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/7334cc4b8c855bd7974c231dfee77b166850b7d6/lean/PEqualNP/Defs). Circuit definitions extracted from the upstream Apache-licensed model.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
