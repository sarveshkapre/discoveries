# The least period of the normalized even terms of A386381

Number theory · 2026-12-15 · Period theorem

**Question.** How long is a repeating block after division by 4ᵐ?

**Result.** Modulo 2ᵏ the least period is 2^max(2,k) for every positive k. At each step beyond eight, a half-period fails.

**Verification.** Lifting verified in Lean. The first nine values and the recurrence coefficient conditions are inputs to the formal result.

**Method and credit.** Mikhail Kurkov introduced A386381. Peter Luschny gave the differential equation. CydeWeys proved the earlier valuation result using residues modulo sixteen. This paper follows the periods at every power of two. Sarvesh Kapre selected the problem and directed the project. OpenAI Codex developed the period and slope arguments, wrote the checkers and Lean proofs, and drafted the paper.

**In this archive.** [Exact dyadic periods for a normalized Euler convolution](<../../solves/reflected-triangle-periods/>)

## Sources

- [Original question](<https://oeis.org/A386381>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/8c77640e6303b119649dea99e224f82d8cf22f7b/solves/reflected-triangle-periods/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/fd03fd4f158c8385f4acf09ffa57b96dbd5d848c/solves/reflected-triangle-periods>)
- [Valuation problem A402435](<https://oeis.org/A402435>)
- [Earlier proof by CydeWeys](<https://github.com/lefttosolve2/open-math-agents/pull/65531>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269011>)
