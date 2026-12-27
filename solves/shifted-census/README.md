# Recovering a shifted Young diagram from its rank census

Preprint 1 • 26 December 2026 • Sarvesh Kapre

[Paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Worley, Problem 2](https://arxiv.org/abs/2509.25446v3)

The counts determine the strict partition. For the unlabelled extension tree, depth 5M suffices when the largest part is at most M.

Candidate solution to the shape interpretation of the second assertion of Worley Problem 2. The same project answers both depth questions of Walker and Ahmed, Remark 7.1. Credit for tree rigidity belongs to the earlier papers. Two fillings of a fixed diagram cannot be distinguished. There is no claim here for ordinary Young tableaux.

Theorem 1 is Shift.shifted_census (ShiftMain.lean), with the full row distribution in Shift.row_census. Theorem 2 and the uniform bounds use Shift.linear_depth, Shift.sibling_bound, Shift.long_siblings, Shift.first_difference, Shift.sharp_example and Shift.every_size. Shift.three_counts is the three-rank formula. The secondary growth-rate estimate of Proposition 8 has a written proof only. See Sections 1 and 8 for the conventions, scope and earlier work. No claim of peer review or priority.

## Replaying the proof

With elan and Lean 4.33.1 available, fetch the pinned Mathlib revision and run the following in a clean directory. The build can use several gigabytes of disk and memory.

```sh
set -e
lake exe cache get
lake build
for module in ShiftWord ShiftBin ShiftCut ShiftPrime ShiftSign ShiftPair ShiftAdvance ShiftMixed ShiftProjection ShiftLayer ShiftLift ShiftMoment ShiftRecover ShiftDistance ShiftMain ShiftBinary ShiftTree ShiftDepth ShiftGap ShiftSharp ShiftThree
do
    lake env leanchecker -v "$module"
done
```

The verification log records the local run against the same pinned Mathlib. Individual project files were compiled with Lean and replayed with leanchecker. Imported Mathlib declarations are trusted. Standard axioms reported by Lean are propext, Classical.choice and Quot.sound. No native decision procedure is required.

## Independent checks

Run from the extracted root. Leave assertions enabled.

```sh
python3 -B checks/shifted.py
python3 -B checks/shift_depth.py
```

Python 3.10+ with standard library only. shifted.py implements ordinary unweighted covers on decreasing positive parts, compares both jump maps, and replicates the worked numerical example. shift_depth.py builds the unlabeled tree bottom-up by child multisets. The decoder sees only subtree identifiers. It recovers all 128 subsets of parts up to seven, then checks the pair of sibling counts for 2 through 20.

## Attribution

The accompanying paper identifies earlier work and the use of AI. OpenAI Codex developed the arguments and computational checks and wrote the draft. Nothing in this package certifies priority or independent review.

## Licenses

Manuscript and original illustrations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof and checking code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The licenses of third-party dependencies are unchanged.
