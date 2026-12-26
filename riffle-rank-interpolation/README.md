# Interpolation bounds for two-block riffle rank in characteristic zero

For the two-block equality tensor, packing the alphabet into a grid followed by interpolation gives exact decompositions of order n raised to 1 + ε for any fixed positive ε in characteristic zero. An integer-power estimate expresses the bounds without real asymptotic notation.

## Scope

The compared declarations give the packed construction and estimates for positive integer denominators. The argument depends on characteristic zero. A uniform linear upper bound remains open. The definition of riffle rank comes from PEqualNP.

## Compared declarations

- [`PackedRiffle.pair_bound`](PairBound.lean)  
  Packed interpolation gives an explicit width whenever the alphabet embeds in a box of side s and dimension t.
- [`PackedRiffle.pair_exponent_one`](PairBound.lean)  
  The integer-power estimate gives exponent at most 1+1/d in characteristic zero for every positive integer d.

## Sources and earlier formalizations

- Sarvesh Kapre. [The two-block riffle-rank exponent in characteristic zero](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/riffle-rank-interpolation/paper.pdf). Formalizes.
- Benjamin Rossman. [Riffle Rank, Definition 3.1](https://users.cs.duke.edu/~br148/riffle-rank.pdf). Background.
- [Riffle-rank discussion and related bounds](https://github.com/open-goat/pequalnp-proofs/discussions/26249). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/riffle-rank-interpolation). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
