# Real rank and the cost of sharing an intersection

If the output of a k-gate program differs from its canonical flat expression, the real rank of the zero-cell matrix is at most 3^k minus two. For every k at least three there is a finite square example at this bound with circuit cost k and formula cost k+1.

## Scope

The general bound of 3^k is due to pjscruggs. This comparison covers the refinement and the witness family over the real numbers. Feedback circuits, general fields and Boolean rank are outside the statements.

## Compared declarations

- [`PEqualNP.SharingRank.Rigidity`](PEqualNP/SharingRank/Rigidity.lean)  
  The rank is bounded by 3^k and loses at least two if the output differs from the displayed canonical flat form.
- [`PEqualNP.SharingRank.NoFlatFamily`](PEqualNP/SharingRank/NoFlatFamily.lean)  
  No clipped intersection of k two-rectangle unions represents the specified family for k at least three.
- [`PEqualNP.SharingRank.ExactFamily`](PEqualNP/SharingRank/ExactFamily.lean)  
  For each k at least three a square example has real rank 3^k minus two, optimal circuit cost k and optimal formula cost k+1.

## Sources and earlier formalizations

- Sarvesh Kapre. [Real rank and the cost of sharing an intersection](https://github.com/sarveshkapre/pequalnp-proofs/blob/67ff702514e53dbcc397068ca5c91014a4a9d70e/notes/star-intersection-atlas/sharing-rank/REPLAY.md). Formalizes.
- pjscruggs. [Star model, quadrangle and rank bounds](https://github.com/open-goat/pequalnp-proofs/discussions/19729). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/7fa107e37fad8b028af6b1050f5fb8ae68bd076d/lean/PEqualNP/SharingRank). Adaptation of the cited proof revision to the Lean module system. The challenge selects the original standalone statements.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
