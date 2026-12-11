# Modulo-three generating series for OEIS A397244

Enumerative combinatorics · 2026-12-07 · Research result

**Question.** What determines the residues of Hanna’s A397244 modulo three?

**Result.** The reduced series satisfies C(x) = 1 + x + x³/C(x³). Every index greater than one not divisible by three has residue zero. The exact ten-state automaton gives N(k) = 2N(k−1) + 2N(k−2) − 3 for k ≥ 3, where N(k) counts nonzero residues below 3^k and starts 1, 2, 4. A written consequence is density one for residue zero.

**Verification.** Lean checked. The kernel checked the generating-series identity, the ten-state coefficient bridge, and the two exact counting recurrences under the source hypotheses. Python independently replayed the counts across 19,683 coefficients. No priority or independent review is claimed.

**Method and credit.** Paul D. Hanna supplied the integer sequence and diagonal equation. The proof constructs a reciprocal series and uses coefficient descent in characteristic three.

**In this archive.** [The modulo-three generating series of OEIS A397244](<../../solves/hanna-a397244-mod-three/>)

## Sources

- [Original sequence and defining equation](<https://oeis.org/A397244>)
