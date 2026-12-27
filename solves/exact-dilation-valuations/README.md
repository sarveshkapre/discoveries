# Exact Dilation Valuations for Colored Binary Partitions

**Literature update.** Rødseth and Sellers already imply a one-color failure. On November 26, senamakel posted finite failures including seven colors. The advance here is the exact seven-color formula across all indices. [Comparison and sources](../../PRIORITY.md#gmulas-5-6)

Paper · Palomar registration

Archived software DOI [10.5281/zenodo.25657245](https://doi.org/10.5281/zenodo.25657245) · [Download the proof ZIP](https://zenodo.org/records/25657245/files/exact-dilation-valuations.zip?download=1)

## Gawron–Miska–Ulas Conjecture 5.5

**Question.** For $2^m$ colors with $m\ge1$ and scale $k\ge m+2$, is the difference between the counts at indices $2^{k+1}n$ and $2^{k-1}n$ divisible by $2^k$ for every $n\ge0$?

**Result.** The paper proves the printed congruence at every admissible scale. At positive indices the exact exponent of two is k + ν₂(n). It also gives sharp thresholds and valuation formulas for every positive even color count.

[Original problem](<https://doi.org/10.1007/s00605-017-1041-2>) · [Claim record](../../catalog/records/gmulas-5-5.md)

## Gawron–Miska–Ulas Conjecture 5.6

**Question.** For $2^m-1$ colors with $m\ge1$ and scale $k\ge m+2$, is the difference between the counts at indices $2^{k+1}n$ and $2^{k-1}n$ divisible by $2^{4\lfloor(k+1)/2\rfloor-2}$ for every $n\ge0$?

**Result.** The classical one-color formula already contradicts the printed conjecture. For seven colors, Kapre’s paper determines the exact valuation at every positive index from scale five onward. At odd indices the predicted bound fails exactly at scales 5, 6, 7 and 9.

[Original problem](<https://doi.org/10.1007/s00605-017-1041-2>) · [Claim record](../../catalog/records/gmulas-5-6.md)

## Attribution and scope

Gawron, Miska and Ulas posed Conjecture 5.5 for powers of two and Conjecture 5.6 for one less than a power of two. Their Lemma 4.4 already gives the first modulus in Conjecture 5.5. Churchhouse conjectured the exact one-color congruence, Rødseth first proved it, and Gupta gave further proofs. At scale 3 and index 1 the difference is 36 − 4 = 32, while the printed conjecture requires divisibility by 64. The seven-color theorem gives the valuation at every scale from five onward as well as the four failures at odd indices. [Rødseth and Sellers, equation (1)](https://www.d.umn.edu/~jsellers/p20.pdf)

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
