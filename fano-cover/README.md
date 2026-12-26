# A four-pair lower bound for fusion covers of the Fano plane

Every mixed or full fusion cover of the given Fano incidence matrix uses at least four pairs. A local profile obstruction is shown for seven-point systems with separating triples and unique lines through pairs.

## Scope

The argument uses the canonical semifilter model of Cavalar and Oliveira and the earlier signed-profile observation linked below. This checks lower bounds only. The constructions and the separate order-three plane calculation are outside these comparisons.

## Compared declarations

- [`FusionFanoLower.no_local_profile_three_of_steiner_seven`](FusionFanoLower.lean)  
  A seven-point incidence system with separating triples and unique lines through pairs has no length-three local profile model.
- [`FusionFanoLower.fano_mixed_lower_bound`](FusionFanoLower.lean)  
  A mixed fusion cover of the given Fano incidence matrix uses at least four pairs.
- [`FusionFanoLower.fano_full_lower_bound`](FusionFanoLower.lean)  
  A full fusion cover of the same matrix also needs at least four pairs.

## Sources and earlier formalizations

- Sarvesh Kapre. [A four-pair lower bound for fusion covers of the Fano plane](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-guide-mixed-plane-tests.md). Formalizes.
- [Research guide for A four-pair lower bound for fusion covers of the Fano plane](https://sarveshkapre.com/projects/p-vs-np/testing-a-plane-from-both-sides/). Formalizes.
- [Original problem for A four-pair lower bound for fusion covers of the Fano plane](https://github.com/open-goat/pequalnp-proofs/discussions/19729). Background.
- [Public result for A four-pair lower bound for fusion covers of the Fano plane](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19929035). Formalizes.
- Cavalar, Oliveira. [Fusion and canonical semifilters](https://arxiv.org/abs/2503.14117). Background.
- [Earlier signed-profile observation](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19913262). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/2a5de9cf5c2de1e1745c0a524e5f99a700d74a8b/notes/star-intersection-atlas/fano-pg3-mixed-covers/lean/FusionFanoLower.lean). The original development at its public commit. This port includes the local imports used by the proofs, introduces Lean module headers and extracts independent theorem statements.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
