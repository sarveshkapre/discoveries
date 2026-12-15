# Four-column arrays via colored partitions

Enumerative combinatorics · 2026-12-13 · Alternate proof

**Question.** How many four-column binary strength-two arrays have 8n + 4 rows up to isomorphism?

**Result.** For n ≥ 1 the answer is the sum of A115266(j) over 0 ≤ j < n. A direct counter reproduces all 25 listed coefficients.

**Verification.** Lean checked. This conjecture has a prior public proof. The local Lean derivation also proves the classification for this special case.

**Method and credit.** The general comparison uses John Stufken and Boxin Tang’s classification. Colin Barker gave the empirical four-column series and Sean A. Irvine posed the partial-sum conjecture. @julianibarz supplied a public Lean proof of that special case. Sarvesh Kapre directed the study. OpenAI Codex developed the consecutive-strength argument and helped with the mathematical exposition, Lean proofs and independent checks.

**In this archive.** [Binary orthogonal arrays at consecutive strengths](<../../solves/orthogonal-array-count/>)

## Sources

- [Original question](<https://oeis.org/A130145>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/9b1ad3b3a3abd824ba40c6241f3ea2b1b3aeefcc/solves/orthogonal-array-count/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/df64222aeef8b3ac95a1e6ee547f3582fc339426/solves/orthogonal-array-count>)
- [Stufken and Tang’s classification](<https://doi.org/10.1214/009053606000001325>)
- [Prior four-column proof](<https://github.com/lefttosolve2/open-math-agents/pull/51035>)
- [Colored partitions](<https://oeis.org/A115266>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25228346>)
