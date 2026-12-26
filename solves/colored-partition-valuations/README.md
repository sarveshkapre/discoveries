# Odd parts of binary partitions and valuations of four-ary partitions

Paper · Palomar registration

Archived software DOI [10.5281/zenodo.25656976](https://doi.org/10.5281/zenodo.25656976) · [Download the proof ZIP](https://zenodo.org/records/25656976/files/colored-partition-valuations.zip?download=1)

## Ulas–Żmija Conjecture 6.6

**Question.** Which positive color counts make the valuations of four-ary partition counts unbounded?

**Result.** Proved all six assertions for positive colors, with positive indices in part (5). The valuation is unbounded exactly when the color count is 6 modulo 8.

[Original problem](<https://doi.org/10.1007/s11139-020-00256-z>) · [Claim record](../../catalog/records/ulas-zmija-6-6.md)

## Ulas–Żmija Conjecture 6.5

**Question.** Is the position of the next nonzero binary digit uniformly bounded for each of the prescribed color counts?

**Result.** With 1,023 colors, every finite odd-part valuation from 12 onward occurs infinitely often. The paper also shows that infinitely many color choices violate the proposed numerical bound.

[Original problem](<https://doi.org/10.1007/s11139-020-00256-z>) · [Claim record](../../catalog/records/ulas-zmija-6-5.md)

## Attribution and scope

Ulas and Żmija posed the conjectures. The paper treats their binary and four-ary partition functions separately. The positivity conditions matter for the quantified formulation of Conjecture 6.6. A separate [partial result on Conjecture 6.7](../../catalog/records/ulas-zmija-6-7-partial.md) is recorded in the catalog.

Kapre directed the research and edited the paper. ChatGPT and Codex contributed substantially to the discoveries, proofs, formalization, calculations and writing. Lean and Nanoda checked the two main proofs.

## Paper and formal evidence

[Preprint PDF](paper.pdf) · [BibTeX](citation.bib) · [Paper page](https://sarveshkapre.com/papers/colored-partition-valuations/) · [Hexagon edition](https://hexagonmath.org/2612.00392v1)

Manuscript edition v1.0.1, dated 2026-11-28. [Palomar entry, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000012&version=1) · [Exact source revision](https://github.com/sarveshkapre/colored-partition-valuations/tree/9816efc09456c1509a23c3d6b5f33614a143c949) · [Implemented theorems](proof/Solution.lean)

- `OddPart.from_product`
- `OddPart.exact_values_recur`
- `Publication.finite_witnesses`
- `BaseFour.S_from_Euler_product`
- `BaseFour.four_dvd_iff`
- `BaseFour.conjecture_6_6`

## Replay

The package pins Lean and Mathlib. From this directory, install the toolchain selected by `proof/lean-toolchain` and run the following commands. The cache download requires network access.

```sh
cd proof
lake exe cache get
lake build
```

`Challenge.lean` is the registry’s statement template and contains placeholders. `Solution.lean` exposes the implemented declarations. The [comparator configuration](proof/comparator.json) names the precise targets.

[Verification record](verification.md) · [Machine-readable provenance](source.json)
