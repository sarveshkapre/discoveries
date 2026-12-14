# Exact deletion minima for unique Hamiltonian cycles on six-row grids

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Lean source at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/6b997fafe0057f19cc8f2349dac6f2498e7f29c1/solves/six-row-grid-minima) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25160751](https://doi.org/10.5281/zenodo.25160751) · [Download the proof ZIP](https://zenodo.org/records/25160751/files/six-row-grid-minima-lean-v1.0.0.zip?download=1)

Remove as few vertices as possible from a six-row grid so that exactly one cycle visits every remaining vertex. For n ≥ 16 columns the minimum is 2⌊n/5⌋ + 2. A finite certificate also gives all fourteen earlier values starting at n = 2.

Lean checks the lower bound and a matching construction for every length from two onward. A separate program reconstructed all 32,256 transitions. Cycles are counted as undirected edge sets.

Maxime Jaccon posed the problem. Rob Pratt and Tomas Sirgedas supplied finite results. The November 2026 Collective experiment on linear lower bounds for nonexceptional widths reported a bound for a wider class of grids. This study determines the exact minimum at width six.

[Source question](https://math.stackexchange.com/questions/5109188/minimum-number-of-forbidden-cells-for-a-unique-loop-on-m-times-n-grid) · [Finite data from Tomas Sirgedas](https://gist.github.com/TomasSirgedas/e3b991bc50bde1d7bb4538c549d2782c)

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The verification run compiled the modules in dependency order in a clean directory with the pinned libraries. The commands below use Lake to reproduce the build. Each kernel check runs separately to limit peak memory.

```sh
lake exe cache get
lake build
lake env leanchecker -v GridWidthSix
lake env leanchecker -v GridWidthSixCompression
lake env leanchecker -v GridWidthSixCounts
lake env leanchecker -v GridWidthSixData
lake env leanchecker -v GridWidthSixExact
lake env leanchecker -v GridWidthSixGridCut
lake env leanchecker -v GridWidthSixHistories
lake env leanchecker -v GridWidthSixLayout
lake env leanchecker -v GridWidthSixLayoutStep
lake env leanchecker -v GridWidthSixLiteral
lake env leanchecker -v GridWidthSixLiteralExact
lake env leanchecker -v GridWidthSixLocal
lake env leanchecker -v GridWidthSixLocalTable
lake env leanchecker -v GridWidthSixRowConnectivity
lake env leanchecker -v GridWidthSixSaturation
lake env leanchecker -v GridWidthSixSplice
lake env leanchecker -v GridWidthSixTiles
lake env leanchecker -v GridWidthSixTrace
python3 -I -B verify.py
```

## Authorship

Sarvesh Kapre directed this study. OpenAI Codex assisted with the mathematics, wrote the formal proofs and code, and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
