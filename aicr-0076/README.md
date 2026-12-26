# Perfect anonymous three-out-of-five sharing

A bit can be recovered from any three of five seats by a decoder that sees only shares. Uniform random seeds give exact pair and singleton distributions. The share and seed spaces have sizes 2^24 and 2^48.

## Scope

This is a verified construction. Con, Li and Mazor previously established existence with smaller six-bit shares. No optimality claim is made.

## Compared declarations

- [`PerfectAnonymous.perfectUniformSharing`](Statement.lean)  
  Recovery from any three seats and exact uniformity of distinct ordered pairs and of single shares.
- [`PerfectAnonymous.share_card`](PerfectAnonymous.lean)  
  The alphabet has 2^24 elements.
- [`PerfectAnonymous.seed_card`](PerfectAnonymous.lean)  
  The dealer seed has 2^48 values.

## Sources and earlier formalizations

- Sarvesh Kapre. [An anonymous three-out-of-five scheme in Lean](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/crypto-0076.md). Formalizes.
- [AICR 0076](https://aicr.info/c/0076/). Background.
- [Source paper for AICR 0076](https://eprint.iacr.org/2025/1984). Background.
- [Cited theorem for AICR 0076](https://eprint.iacr.org/2026/2145). Background.
- [AICR public submission 0076](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/261). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/crypto-conjura.github.io/tree/d8520e81ee6fd6486fcf7dab570af8ae55dab07b/c/0076/lean). Original Lean files proposed in the public AICR contribution. The MIT notice for the AICR contributors is preserved.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
