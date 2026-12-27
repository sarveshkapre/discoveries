# Three multiplicities for squares on the chords of a regular polygon

**Literature update.** Shubham Milind Phal and Gemini give the same total on December 6, including the 32n correction at multiples of 15. Kapre also groups the squares by side length with multiplicities n, 4n and 12n. The count reviewed here is the total. [Comparison and sources](../../PRIORITY.md#square-lengths)

Preprint 1 • 26 December 2026 • Sarvesh Kapre

[Paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25661835) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.square-lengths-regular-polygon-chords) · [P. T. Giavarina dos Santos, OEIS A402844](https://oeis.org/A402844)

There are n(n+1)/2 distinct side lengths. Each occurs n, 4n or 12n times. The exceptional equalities also give the conjectured total count.

The normalized angle list, the integer case analysis and the arithmetic count are checked in Lean. SquareLengths.lean verifies that each exceptional tuple has a unique smaller basic interval and that the interval determines its tuple. The geometric equivalence, the cyclotomic reduction to two cases and the symmetry multiplicities are supplied by the paper.

## Replaying the proof

With elan and Lean 4.33.1 available, fetch the pinned Mathlib revision and run the following in a clean directory. The build can use several gigabytes of disk and memory.

```sh
set -e
lake exe cache get
lake build
for module in SquareGrid SquareTypes SquareCount SquareLengths
do
    lake env leanchecker -v "$module"
done
```

The verification log records the local run against the same pinned Mathlib. Individual project files were compiled with Lean and replayed with leanchecker. Imported Mathlib declarations are trusted. Standard axioms reported by Lean are propext, Classical.choice and Quot.sound. No native decision procedure is required.

## Independent checks

Run from the extracted root. Leave assertions enabled.

```sh
python3 -B checks/chords.py
python3 -B checks/square_grid.py
```

Use Python 3.9 or later. Both programs compute with integer coefficients. The first checks full length histograms, and the second checks both small grids and the orders congruent to two modulo four.

## Attribution

The accompanying paper identifies earlier work and the use of AI. OpenAI Codex developed the arguments and computational checks and wrote the draft. Nothing in this package certifies priority or independent review.

## Licenses

Manuscript and original illustrations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof and checking code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The licenses of third-party dependencies are unchanged.
