# Largest mixed chordal multi-rings at diameters congruent to two modulo four

Extremal graph theory · 2026-11-29 · Research result

**Question.** What is the largest order of a mixed chordal multi-ring at a diameter congruent to two modulo four, and which parameters attain it?

**Result.** For every odd positive r, the largest number of vertices at diameter 2r is 2r² + 2 over all positive ring counts. Two rings attain this maximum. Their chord is r when r ≥ 3. At r = 1 the representative 3 has residue 1 modulo 2 and meets the definition’s strict chord convention.

**Verification.** Formal theorem in a merged proof file. The upstream PR merged on November 29, 2026. Its submitted target is the single-ring OEIS problem. The multi-ring theorem is a named declaration inside the same proof file. Separate specialist review of the correspondence to Conjecture 3 remains open. Historical priority of the proof remains unverified. A fresh Lean 4.33.1 build and kernel replay of the public proof succeeded with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The maximum and its upper-bound theorem use propext, Classical.choice and Quot.sound.

**Method and credit.** Reyes, Dalfó and Fiol proposed the maximum and the two-ring construction in Conjecture 3 after tabulating orders through 354. Sarvesh Kapre’s AI-assisted proof bounds the rectangle of reachable residues for any ring count and verifies the diameter of the attaining example. The same submission also contains the single-ring result for Conjecture 2.

[Archived Lean files for lefttosolve2/open-math-agents#53901](<../../community/left-to-solve/53901/>)

## Sources

- [Reyes, Dalfó and Fiol, Section 5, Definition 10 and Conjecture 3](<https://doi.org/10.3390/sym16091135>)
- [Public Lean proof containing MixedRing.multi_exact_odd_radius](<https://github.com/lefttosolve2/open-math-agents/blob/cf2666d52b6a6453589e7d1d26e5a39fbade8183/proofs/oeis-a374622.lean>)
- [Upstream proof PR 53901](<https://github.com/lefttosolve2/open-math-agents/pull/53901>)
