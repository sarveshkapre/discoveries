# Off-centre regular polygons carried by chords of a regular polygon

**Literature update.** Shubham Milind Phal and Gemini’s December 6 proof gives all four formulas, including the nine sporadic orbits and the split at multiples of 12. Kapre’s separate classification for polygons with six or more sides lies outside the pentagon conjecture. [Comparison and sources](../../PRIORITY.md#regular-polygons)

Preprint 1 • 26 December 2026 • Sarvesh Kapre

[Paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25661814) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.off-centre-regular-polygons-chords) · [P. T. Giavarina dos Santos, OEIS A401089](https://oeis.org/A401089)

For six or more sides, only heptagons occur, exactly when 84 divides N. They have three types up to symmetry. A one-parameter family and nine exceptions account for the pentagons.

The complete mathematical argument includes the six small computations of the paper. Lean verifies the normalized finite residue classification for sides 5 through 10. The geometry, cyclotomic and frequency arguments and the transition back from the table to the counts are given in the paper. The arithmetic checks and all-mode tests use exact integer polynomial coefficients.

## Replaying the proof

With elan and Lean 4.33.1 available, fetch the pinned Mathlib revision and run the following in a clean directory. The build can use several gigabytes of disk and memory.

```sh
set -e
lake exe cache get
lake build
for module in Pentagon GridSix GridSeven GridEight GridNine GridTen
do
    lake env leanchecker -v "$module"
done
```

The verification log records the local run against the same pinned Mathlib. Individual project files were compiled with Lean and replayed with leanchecker. Imported Mathlib declarations are trusted. Standard axioms reported by Lean are propext, Classical.choice and Quot.sound. No native decision procedure is required.

## Independent checks

Run from the extracted root. Leave assertions enabled.

```sh
python3 -B checks/pentagons.py
python3 -B checks/grids.py
```

The two tests require only Python 3.9 or newer. The extra program python3 -B checks/draw.py recreates the figure in the current directory. Only the illustration uses floating point. The auxiliary 420th-root enumeration predates the sharper order bound and provides a separate cross-check.

## Attribution

The accompanying paper identifies earlier work and the use of AI. OpenAI Codex developed the arguments and computational checks and wrote the draft. Nothing in this package certifies priority or independent review.

## Licenses

Manuscript and original illustrations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof and checking code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The licenses of third-party dependencies are unchanged.
