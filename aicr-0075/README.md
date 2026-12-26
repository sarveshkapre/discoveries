# Weak privacy for threshold sharing with sublogarithmic alphabets

For every n at least two, threshold n−1 sharing of a bit with weak privacy is possible with logarithmic alphabet cost bounded by a function sublogarithmic in n.

## Scope

The construction uses five symbols. The compared existence theorem uses the weak privacy definition with a positive factor for each scheme. It does not assert a uniform privacy factor over n. The problem comes from Beimel, Ishai, Kushilevitz and Li.

## Compared declarations

- [`AICR0075.sublogThresholdSharing`](Proof.lean)  
  A weak threshold n−1 scheme exists for all n at least two with sublogarithmic log alphabet size.

## Sources and earlier formalizations

- Sarvesh Kapre. [Weakly private threshold sharing with five symbols](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/crypto-0075.md). Formalizes.
- [AICR 0075](https://aicr.info/c/0075/). Background.
- [Source paper for AICR 0075](https://eprint.iacr.org/2025/1978). Background.
- [AICR public submission 0075](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/258). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/crypto-conjura.github.io/tree/7d00d96f845ab7def2e6780bbfc0427bed3f281b/c/0075/lean). Original Lean files proposed in the public AICR contribution. The MIT notice for the AICR contributors is preserved.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
