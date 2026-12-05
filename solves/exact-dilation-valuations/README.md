# Exact Dilation Valuations for Colored Binary Partitions

Paper · Palomar registration

## Gawron–Miska–Ulas Conjecture 5.5

**Question.** How divisible by two are the differences between colored binary partition counts at dyadically related indices?

**Result.** Proved the published divisibility prediction for positive even color counts. Exact adjacent and two-step valuation formulas give the first scale where each formula holds uniformly.

[Original problem](<https://doi.org/10.1007/s00605-017-1041-2>) · [Claim record](../../catalog/records/gmulas-5-5.md)

## Gawron–Miska–Ulas Conjecture 5.6

**Question.** Does the proposed lower bound on divisibility hold for every odd number of colors?

**Result.** Seven colors give counterexamples. An exact formula holds for all positive arguments from scale five onward. Every positive odd argument violates the predicted bound at scales 5, 6, 7 and 9.

[Original problem](<https://doi.org/10.1007/s00605-017-1041-2>) · [Claim record](../../catalog/records/gmulas-5-6.md)

## Attribution and scope

Gawron, Miska and Ulas posed both conjectures. The positive result concerns even color counts. The seven-color calculation supplies a counterexample to a different conjecture in the same paper.

Kapre directed the research and comparison with the published conjectures. Codex and GPT-6.2 Sol generated the arguments, certificates and Lean proofs and helped draft and audit the paper.

## Paper and formal evidence

[Preprint PDF](paper.pdf) · [BibTeX](citation.bib) · [Paper page](https://sarveshkapre.com/papers/exact-dilation-valuations/) · [Manuscript source](paper.tex) · [Hexagon edition](https://hexagonmath.org/2612.00355v1)

Manuscript edition v1.1.0, dated 2026-11-28. [Palomar entry, version 2](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000084&version=2) · [Exact source revision](https://github.com/sarveshkapre/exact-dilation-valuations/tree/ecb251cde16b80c650fd8d811921011fa73deb6b) · [Implemented theorems](proof/Solution.lean)

- `DilationChallenge.even`
- `DilationChallenge.sharp`
- `DilationChallenge.printed55`
- `DilationChallenge.sevenResidues`
- `DilationChallenge.printed56False`
- `DilationChallenge.sevenAllScales`

## Replay

The package pins Lean and Mathlib. From this directory, install the toolchain selected by `proof/lean-toolchain` and run the following commands. The cache download requires network access.

```sh
cd proof
lake exe cache get
lake build Dilation DilationStatements
```

`Challenge.lean` is the registry’s statement template and contains placeholders. `Solution.lean` exposes the implemented declarations. The [comparator configuration](proof/comparator.json) names the precise targets.

[Verification record](verification.md) · [Machine-readable provenance](source.json)
