# Bounded and logarithmic errors in greedy sequences avoiding sums

Preprint 1 • 26 December 2026 • Sarvesh Kapre

[Paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25661837) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.greedy-sequences-avoiding-sums) · [Hoàng Xuân Thanh, Chapters 1 and 2](https://doi.org/10.5281/zenodo.25410610)

For two positions a distance d apart the exact maximum deficit is ⌊d/2⌋ and the deficit is 2-automatic. All arithmetic progressions have bounded error. A finite test detects logarithmic growth in the general case.

JumpAudit.lean gives universal, the exact maximum, pointwise inequalities and binary automaticity for every positive jump. ProgressionSharp.lean gives Progression.all_progressions for three or more summands. ProgressionBound.lean isolates the counterexample at 0,3,6. OffsetPath.lean gives ThreeOffsets.logarithmic, with the level bounds and witnesses for 0,1,3.

The general finite test, the analytic limit passage and automaticity with three or more summands are on paper. The accompanying Python graph routines check the illustrated examples. The implementation uses size limits and signals when exceeded.

## Replaying the proof

With elan and Lean 4.33.1 available, fetch the pinned Mathlib revision and run the following in a clean directory. The build can use several gigabytes of disk and memory.

```sh
set -e
lake exe cache get
lake build
for module in JumpCore JumpWindow JumpBound JumpAutomatic JumpAudit Progression ProgressionWindow ProgressionBound ProgressionSharp ThreeOffsets OffsetWord OffsetCert OffsetPath
do
    lake env leanchecker -v "$module"
done
```

The verification log records the local run against the same pinned Mathlib. Individual project files were compiled with Lean and replayed with leanchecker. Imported Mathlib declarations are trusted. Standard axioms reported by Lean are propext, Classical.choice and Quot.sound. No native decision procedure is required.

## Independent checks

Run from the extracted root. Leave assertions enabled.

```sh
python3 -B checks/window.py
python3 -B checks/progression.py
python3 -B checks/masks.py
```

The direct tests independently scan the greedy rule, including jumps through 10,000. The table of edge bounds is checked in OffsetCert.lean.

## Attribution

The accompanying paper identifies earlier work and the use of AI. OpenAI Codex developed the arguments and computational checks and wrote the draft. Nothing in this package certifies priority or independent review.

## Licenses

Manuscript and original illustrations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof and checking code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The licenses of third-party dependencies are unchanged.
