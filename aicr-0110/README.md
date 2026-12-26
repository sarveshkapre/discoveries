# Eight-for-five circle sharing over the field of 101 elements

For seven seats on a circle, five consecutive seats can recover five field elements from eight elements per seat. For every unauthorized subset, the observation fibers for different secrets are equivalent. A companion lemma gives sufficient conditions forcing uniform dealer weights.

## Scope

The comparison includes the construction over the field of 101 elements and a conditional weight-rigidity theorem. For the latter, spanning, privacy factorization and joint injectivity are hypotheses. It does not verify these premises for the specific binary matrix. Julsgaard previously established the 8/5 optimum.

## Compared declarations

- [`CircleSharing.eightForFive`](Proof.lean)  
  The eight-for-five scheme over the field of 101 elements satisfies linear decoding and privacy by fiber equivalence.
- [`CircleSharing.weights_constant_of_private_views`](WeightRigidity.lean)  
  With joint injectivity, privacy factorization and a spanning family of view-preserving periods, all dealer weights are equal.

## Sources and earlier formalizations

- Sarvesh Kapre. [Eight-for-five circle encoders over two fields](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/crypto-0110.md). Formalizes.
- [AICR 0110](https://aicr.info/c/0110/). Background.
- [Source paper for AICR 0110](https://doi.org/10.1007/s10623-025-01651-7). Background.
- [Rigidity of the binary dealer distribution](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/6207e7677d8dd4b9d4a3d3d01099deb0e2ed3671/c/0110/pdf/weights.pdf). Adapts.
- [AICR public submission 0110](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/259). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/crypto-conjura.github.io/tree/f23493bdf862532c702901a68972b952ed895263/c/0110/lean). Original Lean files proposed in the public AICR contribution. The MIT notice for the AICR contributors is preserved.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
