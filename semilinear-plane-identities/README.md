# Routing, trace shear and an order-nine incidence example

Four statements give variable-shift routing using complementary wires, an explicit order-nine example with a failure of Desargues, an invertible trace shear with a nonvanishing coefficient conclusion, and a permutation argument for coefficients on fibres.

## Scope

The full asymptotic separation and the infinite family of Hall planes with dense differences require additional written arguments. The finite geometric example concerns order nine.

## Compared declarations

- [`PEqualNP.PlaneSharing.VariableShift`](PEqualNP/PlaneSharing/VariableShift.lean)  
  Complementary wires implement a vector shift by selected powers of a map with three AND gates per bit per selector.
- [`PEqualNP.PlaneSharing.TwistedNine`](PEqualNP/PlaneSharing/TwistedNine.lean)  
  Nine additive slope maps meet the disjointness test and the displayed triangles witness the violation of the Desargues conclusion.
- [`PEqualNP.PlaneSharing.DenseDifferences`](PEqualNP/PlaneSharing/DenseDifferences.lean)  
  The stated trace shear is bijective and the transformed coefficients outside the two initial positions are nonzero.
- [`PEqualNP.PlaneSharing.NormCoefficient`](PEqualNP/PlaneSharing/NormCoefficient.lean)  
  A key-preserving branch automorphism and sign choice followed by an automorphism and nonzero scaling give a permutation.

## Sources and earlier formalizations

- Sarvesh Kapre. [Routing, trace shear and an order-nine incidence example](https://github.com/sarveshkapre/pequalnp-proofs/blob/cb23288828ff000144a37d87f1886b24c0502749/notes/star-intersection-atlas/semilinear-planes/THEOREM.md). Formalizes.
- [Star-intersection model and sharing examples](https://github.com/open-goat/pequalnp-proofs/discussions/23239). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/be060b2b804e481833dfc3305771acd2f3d3ee34/lean/PEqualNP/PlaneSharing). Adapted from these pinned Lean sources using public imports, exposed definitions and standalone challenge statements.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
