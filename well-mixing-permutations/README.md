# Equivalence and prime-field slopes for well-mixing permutations

A permutation of a finite square is well mixing precisely when each forward coordinate forms a Latin square. The equivalence on permutations matches relabeling rows, columns and both symbols, transposing and exchanging the squares. In the family sending (x, y) to (x + y, x + ry) over a prime field, admissible slopes are equivalent precisely when equal or reciprocal.

## Scope

The mixing construction uses nonzero slopes different from one. The classification concerns this family only. The total number of classes, small-order enumeration and any claim of historical priority are outside the formal proof.

## Compared declarations

- [`WellMixingCounts.wellMixing_iff`](LatinBridge.lean)  
  The Latin conditions on the two forward coordinates force both inverse coordinates to be Latin.
- [`WellMixingCounts.isotopic_iff`](LatinBridge.lean)  
  The coordinate equivalence agrees with independent relabelings, simultaneous transpose and exchange of the squares.
- [`WellMixingCounts.slope_classification`](PrimeMix.lean)  
  Under those operations two slope maps over a prime field agree up to equivalence precisely when the slopes coincide or have product one.
- [`WellMixingCounts.finSlope_mixes`](PrimeMix.lean)  
  Every slope other than zero and one gives a well-mixing permutation in the finite index model.
- [`WellMixingCounts.finSlope_isotopic`](PrimeMix.lean)  
  In the finite index model the same equality or reciprocal condition classifies this family.

## Sources and earlier formalizations

- Sarvesh Kapre. [Equivalence and prime-field slopes for well-mixing permutations](https://github.com/sarveshkapre/discoveries/blob/665ad3f04ae7a9c9c7b56507e3b881ccee55e9b6/solves/well-mixing-permutations/paper.pdf). Formalizes.
- Joseph Van Name. [Counting well-mixing permutations](https://mathoverflow.net/questions/454973). Background.
- Judith Egan, Ian M. Wanless. [Small-order enumeration of orthogonal Latin squares](https://arxiv.org/abs/1406.3681). Background.
- Marcus Buffett. [Earlier formal statement on small orders](https://github.com/lefttosolve2/open-math-agents/pull/151361). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/blob/665ad3f04ae7a9c9c7b56507e3b881ccee55e9b6/solves/well-mixing-permutations/README.md). Original Lean proof and stated limits. This port uses public module imports and an independent comparison statement on Lean 4.36.0.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
