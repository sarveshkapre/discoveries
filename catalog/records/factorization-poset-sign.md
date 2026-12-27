# A counterexample to Mirzavaziri and Yaqubi’s Conjecture 8

Combinatorics and number theory · 2026-12-05 · Replication

**Question.** Does their predicted sign rule hold on the factorization poset?

**Result.** At n = 2⁷ · 3⁶ = 93,312 the Möbius value is −57, contradicting the nonnegative prediction. A certificate checks all 1,752 states, the merge relation and Möbius inversion. This leaves the general growth bound open.

**Verification.** Checked with Lean and an independent integer calculation.

**Earlier solution.** TruReTuring exhibited a different failure on November 19. On November 27 andrheabacor posted the same 93,312 witness and a Lean proof. Krstic also reported it on November 29. Kapre’s December 5 certificate independently checks all 1,752 states. [Literature review](<../../PRIORITY.md#factorization-poset-sign>) · [Original question](<https://arxiv.org/html/2611.18194v1#S4>) · [TruReTuring, Nov 19](<https://github.com/the-omega-institute/trureturing/issues/31640>) · [Earlier Lean proof, Nov 27](<https://github.com/andrheabacor/open-conjecture-results/blob/42da500c96ffedcf96b20dd7d298ff0ccb05234a/OpenConjectures/MirzavaziriYaqubi8.lean>) · [Krstic, Corollary 3](<https://doi.org/10.5281/zenodo.24662812>)

**Method and credit.** Mirzavaziri and Yaqubi proposed the sign rule. Kapre directed an AI-assisted search and formal verification. Independent bottom-up enumeration reproduces −57. Sam Hopkins earlier proved the separate prime-power vanishing clause. TruReTuring had already refuted the sign clause. An earlier Lean proof by andrheabacor uses the same witness.

**In this archive.** [A Möbius-sign counterexample](<../../solves/factorization-poset-sign/>)

## Sources

- [Conjecture 8 in the original version](<https://arxiv.org/html/2611.18194v1#S4>)
- [Hopkins on prime powers](<https://mathoverflow.net/a/463198>)
- [Question on growth](<https://mathoverflow.net/q/463087>)
