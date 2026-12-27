# Bounded and logarithmic errors in greedy sequences avoiding sums

Combinatorics on words · 2026-12-26 · Research result

**Question.** Skip sums of earlier terms at fixed relative positions. How far can the resulting sequence fall below the reference sequence?

**Result.** For two positions a distance d apart the exact maximum deficit is ⌊d/2⌋ and the deficit is 2-automatic. All arithmetic progressions have bounded error. A finite test detects logarithmic growth in the general case.

**Verification.** Written proof with Lean checks of the sharp bounds, automaticity and explicit examples. Author preprint. JumpAudit.lean gives universal, the exact maximum, pointwise inequalities and binary automaticity for every positive jump. ProgressionSharp.lean gives Progression.all_progressions for three or more summands. ProgressionBound.lean isolates the counterexample at 0,3,6. OffsetPath.lean gives ThreeOffsets.logarithmic, with the level bounds and witnesses for 0,1,3.

**No earlier solution found.** Thanh’s December 19 book leaves multiples of four from 36 onward open in the pair bound. Sardesai studies consecutive sums. The two results answer 1.21 and refute 2.20(b). The pair bound in 2.20(a) is counted only once. [Literature review](<../../PRIORITY.md#greedy-sums>) · [Original question](<https://doi.org/10.5281/zenodo.25410610>) · [Thanh, Part II](<https://doi.org/10.5281/zenodo.25130320>) · [Sardesai](<https://hexagonmath.org/2612.02505v1>)

**Method and credit.** Sarvesh Kapre directed the investigation and reviewed the preprint. OpenAI Codex identified the questions in Thanh’s book, developed the proofs, wrote the Lean modules and test programs and drafted the paper.

**In this archive.** [Bounded and logarithmic errors in greedy sequences avoiding sums](<../../solves/greedy-sums/>)

## Sources

- [Hoàng Xuân Thanh, Chapters 1 and 2](<https://doi.org/10.5281/zenodo.25410610>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/greedy-sums/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/greedy-sums>)
- [Zenodo preprint](<https://doi.org/10.5281/zenodo.25661837>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.greedy-sequences-avoiding-sums>)
