# Copying, formulas and missing matchings in table circuits

Ten statements on monotone table circuits cover copying rows and columns, weighted formula costs, exact costs for missing matchings and two overlapping finite table censuses.

## Scope

The model tests a single active row and column. The two dated lists overlap. The proofs use project definitions, restriction and read lemmas, and the six-cycle proof by BastianMIllan. Earlier work includes circuits by Bolitow and MrMaleficus, bounds by Zigler and Willakone, the obstruction of Errornesttorn and constructions with negation by Willakone and edmoreno.

## Compared declarations

- [`PEqualNP.Outside.CircuitCopies`](PEqualNP/Outside/CircuitCopies.lean)  
  Surjective row and column copying has additive gate cost under the stated essentiality assumptions.
- [`PEqualNP.Outside.CopyDeskCensus`](PEqualNP/Outside/CopyDeskCensus.lean)  
  Exact monotone gate costs for the listed finite census of 104 tables.
- [`PEqualNP.Outside.FormulaGap`](PEqualNP/Outside/FormulaGap.lean)  
  A family separating positive formula leaf counts and monotone circuit cost.
- [`PEqualNP.Outside.MissingMatching`](PEqualNP/Outside/MissingMatching.lean)  
  Exact bounds with negation for a missing matching and positive bounds for the complement.
- [`PEqualNP.Outside.OriginalCopyFamily`](PEqualNP/Outside/OriginalCopyFamily.lean)  
  Exact gate budgets for surjective copies of the displayed rectangular seed.
- [`PEqualNP.Outside.ThreeMissing`](PEqualNP/Outside/ThreeMissing.lean)  
  Exact gate costs for three missing disjoint pairs, with and without negation, and for the complement.
- [`PEqualNP.Outside.TightFamily`](PEqualNP/Outside/TightFamily.lean)  
  An obstruction for three corners and exact budgets on the displayed finite family.
- [`PEqualNP.Outside.TwinDeskBatch`](PEqualNP/Outside/TwinDeskBatch.lean)  
  The second dated batch overlaps the larger census. It is not an additional set of 49 discoveries.
- [`PEqualNP.Outside.TwinReduction`](PEqualNP/Outside/TwinReduction.lean)  
  Reduction to the weighted leaf count of a table with copied rows and columns.
- [`PEqualNP.Outside.TwinTable`](PEqualNP/Outside/TwinTable.lean)  
  Exact circuit and positive formula costs for the specified copies of a three by three seed.

## Sources and earlier formalizations

- Sarvesh Kapre. [Exact gate counts for table circuits](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/table-circuits/source/README.md). Formalizes.
- [PEqualNP table-circuit definitions, helpers and the six-cycle theorem](https://github.com/open-goat/pequalnp-proofs/tree/e6bfe1a56efc768d244627b78f175b18de1acd6f/lean/PEqualNP). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/table-circuits). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/tree/e6bfe1a56efc768d244627b78f175b18de1acd6f/lean/PEqualNP). The module port uses the indicated project definitions and helpers and the proof of L_meta_6158 by BastianMIllan.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
