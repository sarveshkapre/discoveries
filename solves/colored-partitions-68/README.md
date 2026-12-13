# Lean proofs for Unbounded valuations and nonregularity for a colored senary partition sequence

Sarvesh Kapre · v1.0.0 · December 2026

[Paper and citation](https://sarveshkapre.com/papers/colored-partitions-68/) · [Lean software DOI 10.5281/zenodo.25146754](https://doi.org/10.5281/zenodo.25146754) · [Download the proof ZIP](https://zenodo.org/records/25146754/files/colored-partitions-68-v1.0.0.zip?download=1)

Count partitions into powers of six, using six colors for unit parts and five for every other allowed size. The largest exponent r for which 6ʳ divides the count is unbounded. Its sequence is also not 6-regular.

Lean verifies both conclusions at base six and parameter one. The argument leaves the other composite bases and color parameters open.

[Source problem or prior work](https://doi.org/10.1007/s11139-020-00256-z) · Ulas and Żmija, Conjecture 6.8, base six and parameter one.

## Reproduction

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run the following commands. The release build used a clean source directory and a local cache of the pinned dependencies. The log lists the declarations checked with `#print axioms`.

```sh
lake update
lake exe cache get
lake build
lake env leanchecker -v Audit Cartier DigitMatrices MatrixBounds ModularIteration Nonregular PrimeDenominator RationalDigits Regularity RepeatedTwo ResidueLevels SmallMatrices Source ValuationAutomatic
python3 -I -B sections.py
```

[Verification log](replay.txt) · [Proof revision](https://github.com/sarveshkapre/discoveries/tree/455bd8e7ad35d92e4be0a9a040e54573e6d30ee2/solves/colored-partitions-68)

## Authorship and license

Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript. The original software is available under the [MIT license](LICENSE). External dependencies retain their respective licenses. No priority or peer review is claimed.

## Paper

[Read the paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
