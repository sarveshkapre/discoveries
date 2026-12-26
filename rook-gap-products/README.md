# Binary gaps, a factorial cube and a pairwise cancellation identity

The binary recurrence for A290615 has exactly one solution. At the alternating binary arguments (4^n − 1) divided by 3 using natural division, it gives the cube of the factorial of the integer part of (n + 1)/2. Pairing successive odd and even blocks gives an equality of finite sums of power series.

## Scope

The formal proof establishes uniqueness, the cube formula and the paired algebraic identity. The interpretation in terms of maximal rook placements is a written argument. Earlier formulas of Peter Taylor and Max Alekseyev already imply the conjectured identities.

## Compared declarations

- [`KurkovA290615.cube_with_unique_sequence`](GapWeights.lean)  
  A unique sequence satisfies the binary recurrence. Its values on the alternating strings are cubes of factorials.
- [`KurkovA290615.adjacent_cancellation`](GapSeries.lean)  
  The discrepancy in an odd block cancels with the discrepancy in the next even block.
- [`KurkovA290615.finite_total_cancellation`](GapSeries.lean)  
  All finite sums of the paired blocks agree.
- [`KurkovA290615.formal_series_equality`](GapSeries.lean)  
  The paired finite sums agree as rational formal power series.

## Sources and earlier formalizations

- Sarvesh Kapre. [Binary gaps, a factorial cube and a pairwise cancellation identity](https://github.com/sarveshkapre/discoveries/blob/665ad3f04ae7a9c9c7b56507e3b881ccee55e9b6/solves/rook-gap-products/paper.pdf). Formalizes.
- Kurkov. [A290615 and the original questions](https://oeis.org/A290615). Background.
- Peter Taylor. [Earlier cube formula](https://mathoverflow.net/a/404182). Background.
- Max Alekseyev. [Earlier gap product](https://mathoverflow.net/a/405996). Background.
- [Partial sums by bit length](https://mathoverflow.net/a/406085). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/blob/665ad3f04ae7a9c9c7b56507e3b881ccee55e9b6/solves/rook-gap-products/README.md). Original Lean proof and stated limits. This port uses public module imports and an independent comparison statement on Lean 4.36.0.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
