# A recurrence between consecutive strengths of binary arrays

Enumerative combinatorics · 2026-12-13 · Written theorem

**Question.** When does the number of isomorphism classes for d + 2 columns first differ from that for d + 3 columns and strength d + 1, at the same index and even d ≥ 2?

**Result.** With gⱼ counting classes at strength j and j + 2 columns, g_{d+1}(λ) − g_d(λ) equals g_{d+1}(λ − 2(d + 3)). Set gⱼ(0) = 1 and take negative indices as zero. The first difference is one.

**Verification.** Bijections checked in Lean. The general classification is an input. Lean proves the recurrence for reduced parameters. The paper derives exact quasiperiods from the series.

**No earlier match for this finding.** Stufken and Tang classified the arrays. The four-column identity in A130145 already had a Lean proof by julianibarz. The recurrence here compares d + 2 columns at strength d with d + 3 columns at strength d + 1 for every even d ≥ 2. [Literature review](<../../PRIORITY.md#array-adjacent-strengths>) · [OEIS A130145](<https://oeis.org/A130145>) · [Stufken and Tang](<https://doi.org/10.1214/009053606000001325>) · [Four-column proof](<https://github.com/lefttosolve2/open-math-agents/pull/51035>)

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
