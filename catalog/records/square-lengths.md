# Three multiplicities for squares on the chords of a regular polygon

Combinatorial geometry · 2026-12-26 · Research result

**Question.** How many squares of each side length lie on the sides and diagonals of a regular 4n-gon?

**Result.** There are n(n+1)/2 distinct side lengths. Each occurs n, 4n or 12n times. The exceptional equalities also give the conjectured total count.

**Verification.** Written proof with a Lean classification after geometric reduction. Author preprint. The normalized angle list, the integer case analysis and the arithmetic count are checked in Lean. SquareLengths.lean verifies that each exceptional tuple has a unique smaller basic interval and that the interval determines its tuple. The geometric equivalence, the cyclotomic reduction to two cases and the symmetry multiplicities are supplied by the paper.

**Earlier solution.** Shubham Milind Phal and Gemini give the same total on December 6, including the 32n correction at multiples of 15. Kapre also groups the squares by side length with multiplicities n, 4n and 12n. The count reviewed here is the total. [Literature review](<../../PRIORITY.md#square-lengths>) · [OEIS A402844](<https://oeis.org/A402844>) · [Phal · total count](<https://github.com/shubhamphal/oeis-a402844/blob/078c7fde7ba7365a388453d5b35ca15cc171cf33/paper/oeis_a402844.tex>) · [Formalization](<https://github.com/shubhamphal/oeis-a402844/blob/078c7fde7ba7365a388453d5b35ca15cc171cf33/README.md>)

**Method and credit.** Sarvesh Kapre directed the investigation and reviewed the preprint. OpenAI Codex developed the geometric and arithmetic arguments, wrote the Lean files and enumerations and drafted the paper.

**In this archive.** [Three multiplicities for squares on the chords of a regular polygon](<../../solves/square-lengths/>)

## Sources

- [P. T. Giavarina dos Santos, OEIS A402844](<https://oeis.org/A402844>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/square-lengths/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/square-lengths>)
- [Zenodo preprint](<https://doi.org/10.5281/zenodo.25661835>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.square-lengths-regular-polygon-chords>)
