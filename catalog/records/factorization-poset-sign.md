# A counterexample to Mirzavaziri and Yaqubi’s Conjecture 8

Combinatorics and number theory · 2026-12-05 · Counterexample

**Question.** Does their predicted sign rule hold on the factorization poset?

**Result.** At n = 2⁷ · 3⁶ = 93,312 the Möbius value is −57, contradicting the nonnegative prediction. A certificate checks all 1,752 states, the merge relation and Möbius inversion. This leaves the general growth bound open.

**Verification.** Checked with Lean and an independent integer calculation.

**Method and credit.** Mirzavaziri and Yaqubi proposed the sign rule. Kapre directed an AI-assisted search and formal verification. Independent bottom-up enumeration reproduces −57. Sam Hopkins earlier proved the separate prime-power vanishing clause. Historical priority for the sign counterexample is unresolved.

**In this archive.** [A Möbius-sign counterexample](<../../solves/factorization-poset-sign/>)

## Sources

- [Conjecture 8 in the original version](<https://arxiv.org/html/2611.18194v1#S4>)
- [Hopkins on prime powers](<https://mathoverflow.net/a/463198>)
- [Question on growth](<https://mathoverflow.net/q/463087>)
