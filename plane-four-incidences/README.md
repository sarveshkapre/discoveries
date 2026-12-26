# A 64-gate lower bound with at most four residual incidences on the order-three plane

Consider the graph function of the 52 incidences between the 13 points and 13 lines of the projective plane of order three. If a minimum AND/OR circuit in top form leaves at most four incidences residual, it uses at least 64 gates. In particular, a monotone circuit of size at most 63 and fan-in at most two would yield a minimum top form with at least five residual incidences.

## Scope

The lower bound requires the stated condition on the residual incidences in a least top form. The argument includes the four-edge star. It does not decide the unrestricted 63-gate question or include the separate six-incidence certificate computation.

## Compared declarations

- [`PlaneBound.four_size`](PlaneBound.lean)  
  At most four residual incidences force a least top-form circuit to have at least 64 gates.
- [`PlaneBound.five_required`](PlaneBound.lean)  
  An exact fan-in-two circuit of size at most 63 would give a least top form with at least five residual incidences.
- [`PlaneBound.repeat_four`](PlaneBound.lean)  
  Under the four-incidence bound each matching gives a lower bound for the number of repeated wire reads.
- [`PlaneDesk.four_for_desk`](PlaneDesk.lean)  
  The same 64-gate lower bound holds for any graph specified by these incidence coordinates.
- [`PlaneDesk.five_for_monotone`](PlaneDesk.lean)  
  The necessary condition also holds starting from an arbitrary monotone circuit with at most two inputs per gate.

## Sources and earlier formalizations

- Sarvesh Kapre. [The full order-three projective plane](https://github.com/sarveshkapre/pequalnp-proofs/blob/8ad50440ecd2520a5e3c727f7b1a19f079cac700/research/L-meta-17625/README.md#the-full-order-three-projective-plane). Formalizes.
- Amritpal Nijjar. [Question on residual edges and repeated reads](https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19908366). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/8ad50440ecd2520a5e3c727f7b1a19f079cac700/research/L-meta-17625/plane/PlaneDesk.lean). The four-incidence development in PlaneBound and PlaneDesk. This port adapts the imports and exposes definitions in Lean 4.36.0.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/pull/12606). Robert Penner’s reduction treated the case of at most three residual incidences.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/pull/22541). A related plane bound assumes a weighted budget of at most three.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/pull/11107). The routing arguments use Myles Li’s work for the eleven-vertex problem and its cited predecessors.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/tree/e6bfe1a56efc768d244627b78f175b18de1acd6f/lean/PEqualNP). Definitions and upstream lemmas on circuit normalization, routing and graph functions. The original source files are cited at this revision.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
