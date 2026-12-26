# Complementation by separators and an integer trace bound for formula forests

The separator argument factors the complement of an acyclic circuit. For formula forests with k gates and t nonleaf gates the number n of syntactic rejection certificates satisfies n times 4^t at most 2^k times 3^t. A local equivalence explains how selected requirements can move into a suffix label.

## Scope

The comparison covers three structural statements. It does not cover the asymptotic cost law, the balanced ordering argument or the treewidth corollaries.

## Compared declarations

- [`PEqualNP.PaidDepth.SeparatorComplement`](PEqualNP/PaidDepth/SeparatorComplement.lean)  
  The separator condition gives an exact rectangular description of rejection at every row and column.
- [`PEqualNP.PaidDepth.FormulaTraceBound`](PEqualNP/PaidDepth/FormulaTraceBound.lean)  
  Every forest in the stated inductive class satisfies n times 4^t at most 2^k times 3^t.
- [`PEqualNP.PaidDepth.MatchedPrefix`](PEqualNP/PaidDepth/MatchedPrefix.lean)  
  The specified prefix and suffix assignments give the equivalent local rejection condition with shared gates.

## Sources and earlier formalizations

- Sarvesh Kapre. [Complementation by separators and an integer trace bound for formula forests](https://github.com/sarveshkapre/pequalnp-proofs/blob/d35043f978fe56442add92930e1f93160999bef3/notes/star-intersection-atlas/paid-depth/structure/REPLAY.md). Formalizes.
- [Star-intersection model and sharing examples](https://github.com/open-goat/pequalnp-proofs/discussions/23239). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/ed2ef8e56e017d9e6b939f79d2ecdc5e70746eae/lean/PEqualNP/PaidDepth). Adapted from these pinned Lean sources using public imports, exposed definitions and standalone challenge statements.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
