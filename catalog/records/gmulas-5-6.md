# Gawron–Miska–Ulas Conjecture 5.6

Number theory · 2026-11-29 · Research result

**Question.** For $2^m-1$ colors with $m\ge1$ and scale $k\ge m+2$, is the difference between the counts at indices $2^{k+1}n$ and $2^{k-1}n$ divisible by $2^{4\lfloor(k+1)/2\rfloor-2}$ for every $n\ge0$?

**Result.** The classical one-color formula already contradicts the printed conjecture. For seven colors, Kapre’s paper determines the exact valuation at every positive index from scale five onward. At odd indices the predicted bound fails exactly at scales 5, 6, 7 and 9.

**Verification.** Registered proof.

**No earlier match for this finding.** Rødseth and Sellers already imply a one-color failure. On November 26, senamakel posted finite failures including seven colors. The advance here is the exact seven-color formula across all indices. [Literature review](<../../PRIORITY.md#gmulas-5-6>) · [Conjecture 5.6](<https://arxiv.org/abs/1703.01955>) · [Original question](<https://doi.org/10.1007/s00605-017-1041-2>) · [Weisstein, MathWorld](<https://mathworld.wolfram.com/ColoredBase-PowerPartition.html>) · [Rødseth–Sellers, Eq. (1)](<https://doi.org/10.1006/jcta.2001.3223>) · [Earlier finite failures](<https://github.com/senamakel/conjectures-lean/blob/b9efc7e439dea19871f191525d5961c3b0751e5a/conjectures/gmu-binary-partitions/README.md>)

**Recorded outcome.** Disproved.

**Method and credit.** Churchhouse conjectured the exact one-color congruence, Rødseth first proved it, and Gupta gave further proofs. At scale 3 and index 1 the difference is 36 − 4 = 32, while the printed conjecture requires divisibility by 64. Kapre directed the research and comparison with the published conjectures. Codex and GPT-6.2 Sol generated the arguments, certificates and Lean proofs and helped draft and audit the paper.

**In this archive.** [Exact Dilation Valuations for Colored Binary Partitions](<../../solves/exact-dilation-valuations/>)

## Sources

- [Original problem](<https://doi.org/10.1007/s00605-017-1041-2>)
- [Preprint](<https://hexagonmath.org/2612.00355v1>)
- [Lean proof](<https://github.com/sarveshkapre/exact-dilation-valuations/blob/ecb251cde16b80c650fd8d811921011fa73deb6b/SevenLift.lean>)
- [Palomar](<https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000084&version=2>)
- [Paper page](<https://sarveshkapre.com/papers/exact-dilation-valuations/>)
- [Rødseth and Sellers, Binary Partitions Revisited, equation (1)](<https://www.d.umn.edu/~jsellers/p20.pdf>)
- [Open Math Agents catalog proposal](<https://github.com/lefttosolve2/open-math-agents/issues/39647>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25657245>)
