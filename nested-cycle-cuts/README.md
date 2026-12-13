# Nested cutoffs for one-round cycle coloring

An explicit one-round rule on oriented cycles uses 24 independent random bits per vertex and cuts more than 0.758841614915536 of the edges in expectation. The rule uses unequal outer intervals and inverts the inner response. It beats the exact supremum of the centered recursive family, which is determined by a cubic root.

## Statement and argument

On an oriented cycle with at least four vertices, each vertex sees the independent uniform random seeds at itself and its two neighbors, in order. Each applies the same Borel binary rule. Adjacent windows involve four independent seeds. By identical marginal distributions the two directions of a color change have equal probability, so the cut fraction is twice the probability of a one-to-zero transition. Write λ₃ for the supremum of the latter over all such rules.

1. [NestedCut.algebraic_bound](NestedOptimum.lean) gives the centered family’s supremum (37 − 9r²)/48 for a root r in (0,1) of 3r³ + 3r² + 3r = 1. The centered family uses equal outer intervals at each recursive step. The polynomial gain inequality bounds each layer, and increasingly fine integer cutoffs approach the bound.
2. [NestedCut.Unequal.flipped_probability](Flipped.lean) gives the exact cut fraction 30060813394557476480069080049 / 39614081257132168796771975168. The sixteen pairs in `widths24` split the alphabet of size 2²⁴. A recurrence computes the literal finite count, and equal bins transfer it to real uniform seeds.
3. [NestedCut.Unequal.flipped_bound](Flipped.lean) verifies measurability and places this fraction strictly above both the centered optimum and 0.758841614915536, and at most 2λ₃. This improves the earlier recursive construction of Flin and coauthors.

The sharp optimum is for the centered family only. The asymmetric construction gives a lower bound for the unrestricted optimum 2λ₃, whose exact value remains open. No claim is made for deterministic labels or cycles shorter than four vertices.

## Provenance

- [Nested cutoffs for one-round cycle coloring](https://github.com/sarveshkapre/discoveries/blob/782cc696fd540a3193335755c70438e5bc74dbb6/solves/nested-cycle-cuts/paper.pdf). Sarvesh Kapre. Preprint v2, 12 December 2026, centered optimum and unequal cutoffs.
- [On the independence number of de Bruijn graphs](https://arxiv.org/abs/2604.14671v2). P. Majer, M. Novaga. Equations (1) and (2), directed shift constant.
- [2-Coloring Cycles in One Round](https://arxiv.org/abs/2603.04235v2). M. Flin, A. Raevskaya, R. Stimpert, J. Suomela, Q. Yang. Recursive cutoff construction and earlier lower bound.

- [Related formalization](https://github.com/sarveshkapre/discoveries/tree/782cc696fd540a3193335755c70438e5bc74dbb6/solves/nested-cycle-cuts). The earlier Lean 4.33.1 development supplies the definitions and proofs. This port separates the statements from their proofs and updates the modules for Lean 4.36.
- [Related formalization](https://github.com/suomela/2-coloring-1-round/blob/aa04b54db9a48d7a5084e263c147607af7744498/Distributed2Coloring/UpperBound/Recursive3Param.lean). Earlier recursive construction. This project develops a separate implementation.
- [Related formalization](https://github.com/suomela/2-coloring-1-round/blob/aa04b54db9a48d7a5084e263c147607af7744498/Distributed2Coloring/UpperBound/Recursive3Param/Final.lean). Earlier exact probability calculation.
- [Related formalization](https://doi.org/10.5281/zenodo.25146782). Archived release of the earlier development. This registry edition uses Lean 4.36.0 and separate statement and proof modules.

## Authorship and verification

OpenAI Codex developed the mathematical arguments, wrote the Lean proofs, drafted the text and prepared the Lean 4.36 port. Sarvesh Kapre directed the research and selected the result for submission. The starting construction is due to Flin and coauthors. The Lean implementation was written independently of their code. Codex checked the statement against the source, compared the separately elaborated declarations and replayed the proofs locally. This submission makes no claim of external peer review or historical priority.

[Challenge.lean](Challenge.lean) states the three claims using only Mathlib imports. Its three intentional proof holes delimit the statements for Comparator. [Solution.lean](Solution.lean) imports the proofs and prints their axioms. The permitted axioms are propositional extensionality, classical choice and quotient soundness. See [comparator.json](comparator.json) for the exact list of names and [formalization.yaml](formalization.yaml) for the metadata.

To compile with the pinned Lean 4.36.0 and Mathlib versions, run these commands in this directory. The build alone does not run the Palomar checks.

```sh
lake exe cache get
lake build
```
