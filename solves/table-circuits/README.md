# Exact gate counts for table circuits

Circuit complexity · Lean proofs in the PEqualNP model

## A copy theorem for 104 circuit budgets

**Question.** What does duplicating a row or column cost in the table-circuit model?

**Result.** A Lean-checked copy theorem gives exact minima for 104 posted table instances, each one gate above its proposed budget.

[Claim record](../../catalog/records/pnp-guide-copy-census.md)

## Exact circuit and formula sizes on square tables

**Question.** How large a gap can shared wires create if every AND and OR is charged?

**Result.** For an explicit promised square table at every n ≥ 3, a circuit needs exactly 2n gates and a formula needs 3n − 3. Lean checks both minima.

[Claim record](../../catalog/records/pnp-guide-square-table.md)

## A six-gate circuit with three missing cells

**Question.** What is the price of complementing three disjoint exceptions in a row–column table?

**Result.** The complement costs six gates with NOT and R + C + 1 using only AND and OR, when there is a spare row and column. A generalization covers disjoint exceptions.

[Claim record](../../catalog/records/pnp-guide-negation-exceptions.md)

## Attribution and scope

The [source notes](source/README.md) give the prior constructions and lower bounds, including work by MrMaleficus, Willakone, edmoreno and BastianMIllan. The census applies a theorem to 104 distinct posted budgets. The formula-versus-circuit result concerns the explicit promised family.

## Replay

[Lean proofs](source/proofs/) · [104 instance statements](source/data/desk-statements.json) · [Earlier work and full replay instructions](source/README.md) · [Pinned source](https://github.com/sarveshkapre/pequalnp-proofs/tree/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits)

Run `python3 -I -B source/checks/check_copies.py` for the small exhaustive checks and reconstruction of the 104 desk statements. The full formal replay uses the pinned PEqualNP environment identified in the source notes.

[Verification record](verification.md) · [Machine-readable provenance](source.json)
