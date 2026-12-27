# The golden-ratio limit for Hanna’s A251572

Analytic combinatorics · 2026-12-13 · Research result

**Question.** For A(0) = 1 and (1−x)A(x) = A(x²+x³), what is the limiting ratio of consecutive coefficients?

**Result.** The limit for Hanna’s sequence A251572 is the golden ratio. More generally, for positive α and β, the substitution αx² + βx³ gives limit 1/r when αr + βr² = 1 and r lies strictly between zero and one.

**Verification.** Lean-checked. The same proof gives 2 for A251581 and 1 + √2 for A251582. All three limits already occur in the Lean file for A251582. This paper presents the common argument.

**No earlier solution found.** Kapre’s November 29 submission proves both limits and the golden-ratio case A251572. CydeWeys’s later A251581 proof uses that argument. The earlier theorem flagged by reviewers is Kapre’s own. The two predicted limits count as one result. [Literature review](<../../PRIORITY.md#composition-a251572>) · [OEIS A251581](<https://oeis.org/A251581>) · [OEIS A251582](<https://oeis.org/A251582>) · [OEIS A251572](<https://oeis.org/A251572>) · [Common proof](<https://github.com/lefttosolve2/open-math-agents/pull/49090>) · [CydeWeys](<https://github.com/lefttosolve2/open-math-agents/pull/66455>) · [Review of both dates](<https://github.com/lefttosolve2/open-math-agents/issues/317188>)

**Method and credit.** Paul D. Hanna posed the three questions. Sarvesh Kapre’s A251582 proof includes the general ratio theorem and all three specializations. CydeWeys used the general argument in the merged A251581 proof. Sarvesh Kapre directed this study. OpenAI Codex assisted with the mathematics, wrote the formal proofs and code, and drafted the manuscript.

**In this archive.** [Consecutive coefficient ratios for a family of composition series](<../../solves/composition-coefficient-ratios/>)

## Sources

- [Original question](<https://oeis.org/A251572>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/6b997fafe0057f19cc8f2349dac6f2498e7f29c1/solves/composition-coefficient-ratios/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/6b997fafe0057f19cc8f2349dac6f2498e7f29c1/solves/composition-coefficient-ratios>)
- [Kapre’s A251582 proof](<https://github.com/lefttosolve2/open-math-agents/pull/49090>)
- [A251581 proof by CydeWeys](<https://github.com/lefttosolve2/open-math-agents/pull/66455>)
- [Merged Lean file containing ratio_a251572](<https://github.com/lefttosolve2/open-math-agents/blob/a354971b8bc8279c55e968224b412cf7b7e98e8d/proofs/oeis-a251582.lean>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25160767>)
