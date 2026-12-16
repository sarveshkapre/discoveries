# Two isometric residue classes in A386381

Number theory · 2026-12-15 · Interpolation

**Question.** What happens to the normalized successive differences at dyadic steps?

**Result.** Their residues stabilize uniformly. The 2-adic interpolation takes inputs 0 and 7 modulo eight isometrically onto the full classes 1 and 7 respectively.

**Verification.** Slope stability verified in Lean. The passage from the slope estimates to a continuously differentiable extension is on paper. The isometries are restricted to the two stated input classes.

**Method and credit.** Mikhail Kurkov introduced A386381. Peter Luschny gave the differential equation. CydeWeys proved the earlier valuation result using residues modulo sixteen. This paper follows the periods at every power of two. Sarvesh Kapre selected the problem and directed the project. OpenAI Codex developed the period and slope arguments, wrote the checkers and Lean proofs, and drafted the paper.

**In this archive.** [Exact dyadic periods for a normalized Euler convolution](<../../solves/reflected-triangle-periods/>)

## Sources

- [Original question](<https://oeis.org/A386381>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/8c77640e6303b119649dea99e224f82d8cf22f7b/solves/reflected-triangle-periods/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/fd03fd4f158c8385f4acf09ffa57b96dbd5d848c/solves/reflected-triangle-periods>)
- [Valuation problem A402435](<https://oeis.org/A402435>)
- [Earlier proof by CydeWeys](<https://github.com/lefttosolve2/open-math-agents/pull/65531>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269011>)
