# Off-centre regular polygons carried by chords of a regular polygon

Discrete geometry · 2026-12-26 · Research result

**Question.** Which regular polygons with at least five sides can be traced off-centre along the chords of a regular N-gon?

**Result.** For six or more sides, only heptagons occur, exactly when 84 divides N. They have three types up to symmetry. A one-parameter family and nine exceptions account for the pentagons.

**Verification.** Written proof with six finite classifications checked in Lean. Author preprint. The complete mathematical argument includes the six small computations of the paper. Lean verifies the normalized finite residue classification for sides 5 through 10. The geometry, cyclotomic and frequency arguments and the transition back from the table to the counts are given in the paper. The arithmetic checks and all-mode tests use exact integer polynomial coefficients.

**Earlier solution.** Shubham Milind Phal and Gemini’s December 6 proof gives all four formulas, including the nine sporadic orbits and the split at multiples of 12. Kapre’s separate classification for polygons with six or more sides lies outside the pentagon conjecture. [Literature review](<../../PRIORITY.md#regular-polygons>) · [OEIS A401089](<https://oeis.org/A401089>) · [Phal · four formulas](<https://github.com/shubhamphal/oeis-a401089/blob/0b5c3590c6602abbac87cfe0ee5b35ab5d0278d1/paper/oeis_a401089.tex>) · [Formalization](<https://github.com/shubhamphal/oeis-a401089/blob/0b5c3590c6602abbac87cfe0ee5b35ab5d0278d1/README.md>) · [Another prior proof](<https://github.com/study8677/obscure-conjectures/commit/118cf380f87c4b8c9d6395237330dbaca5499d8e>)

**Method and credit.** Sarvesh Kapre directed the investigation and reviewed the preprint. OpenAI Codex developed the proof, illustrated the three heptagons, implemented the finite checks and drafted the paper.

**In this archive.** [Off-centre regular polygons carried by chords of a regular polygon](<../../solves/regular-polygons/>)

## Sources

- [P. T. Giavarina dos Santos, OEIS A401089](<https://oeis.org/A401089>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/regular-polygons/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/regular-polygons>)
- [Zenodo preprint](<https://doi.org/10.5281/zenodo.25661814>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.off-centre-regular-polygons-chords>)
