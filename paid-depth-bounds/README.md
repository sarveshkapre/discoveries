# Fooling sets and balanced formulas at bounded intersection depth

A fooling set for a layered star circuit injects into subsets of at most 2^d labels from 8k+2 labels when every selected output has level at most d. Two formula constructions give explicit gate counts for blocks of rectangle tests and for the complement of a parallel layer.

## Scope

Levels in the lower bound start at zero. The constructions concern the specified block predicates. The full asymptotic discussion, experiments and affine variants are separate.

## Compared declarations

- [`PEqualNP.PaidDepth.FoolingBound`](PEqualNP/PaidDepth/FoolingBound.lean)  
  A fooling set has size at most the number of subsets of size at most 2^d of the displayed finite slot type.
- [`PEqualNP.PaidDepth.DigitFormula`](PEqualNP/PaidDepth/DigitFormula.lean)  
  An intersection of 2^h blocks of b rectangles has a balanced formula at depth h+1 with (b+1)2^h minus one paid gates.
- [`PEqualNP.PaidDepth.ParallelComplement`](PEqualNP/PaidDepth/ParallelComplement.lean)  
  A parallel layer grouped in 2^h blocks of g tests admits a complement formula at depth h+1 with (2^g+1)2^h minus one paid gates.

## Sources and earlier formalizations

- Sarvesh Kapre. [Fooling sets and balanced formulas at bounded intersection depth](https://github.com/sarveshkapre/pequalnp-proofs/blob/075dbd65ca924f12d23b6faa28627f187344ccc7/notes/star-intersection-atlas/paid-depth/REPLAY.md). Formalizes.
- [Star-intersection model and the sharing question](https://github.com/open-goat/pequalnp-proofs/discussions/23239). Background.
- pjscruggs. [Star-intersection model and two-gate classification](https://github.com/pjscruggs/pequalnp-proofs/blob/7da7d81614b93ea808c11ac27f27136942fec385/notes/star-intersection-atlas/TwoIntersections.lean). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/f0b1426a29fae120743f3f3f99bc8f7a14b9c2d9/lean/PEqualNP/PaidDepth). Module-system port of the pinned Lean proofs with separate standalone statements and original notices retained.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
