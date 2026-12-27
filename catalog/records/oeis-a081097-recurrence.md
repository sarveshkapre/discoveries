# Periodic affine recurrences of every prescribed order from two onward

Number theory · 2026-12-13 · Research result

**Question.** For each nonsquare integer m ≥ 2, do the positive solutions of Cloitre’s nested floor equation satisfy a recurrence of order m?

**Result.** Cloitre’s equation contains two floor operations. Its positive solutions split into two possible Pell norm classes. For each nonsquare integer m ≥ 2, one period works for affine recurrences of every prescribed order r ≥ 2, including r = m.

**Verification.** Lean-checked. Lean checks the increasing enumeration, the periodic rational coefficients and the nonzero coefficient on the oldest term. The order is prescribed. Minimality is a separate question.

**Follows from earlier work.** Hu Tianze’s December 7 proof gives periodic rational order two. In §3, any two distinct admissible Pell vectors are independent. Taking lags 1 and r gives the prescribed recurrence, and independence from lag 1 forces a nonzero coefficient at lag r. This last step is an inference from Hu’s proof. [Literature review](<../../PRIORITY.md#oeis-a081097-recurrence>) · [OEIS A081097](<https://oeis.org/A081097>) · [Hu Tianze · proof](<https://github.com/Kepler16f/AI4Math-Exploration/blob/45515d629f392323c3673fa69b6ee30e9759b6b3/results/number-theory/oeis-a081097/paper/proof.zh.md>) · [Classification](<https://github.com/Kepler16f/AI4Math-Exploration/blob/45515d629f392323c3673fa69b6ee30e9759b6b3/results/number-theory/oeis-a081097/README.md>) · [Earlier m = 5 proof](<https://github.com/lefttosolve2/open-math-agents/pull/76426>)

**Community update.** Left to Solve flagged the earlier proof by caa1982 as a mismatch with the question. It handles m = 5. This work addresses every nonsquare m ≥ 2. [Left to Solve](<https://lefttosolve.com/p/oeis-a081097>) · [Lean proof](<https://github.com/lefttosolve2/open-math-agents/pull/76426>)

**Method and credit.** Benoit Cloitre posed the question. The earlier formal proof by caa1982 treats the explicit formulas for m = 5. Here the coefficients are rational and periodic in the index. Sarvesh Kapre directed this study. OpenAI Codex assisted with the mathematics, wrote the formal proofs and code, and drafted the manuscript.

**In this archive.** [Periodic recurrences for Cloitre’s floor equation](<../../solves/cloitre-floor-recurrences/>)

## Sources

- [Original question](<https://oeis.org/A081097>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/6b997fafe0057f19cc8f2349dac6f2498e7f29c1/solves/cloitre-floor-recurrences/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/6b997fafe0057f19cc8f2349dac6f2498e7f29c1/solves/cloitre-floor-recurrences>)
- [Fixed case m = 5 by caa1982](<https://github.com/lefttosolve2/open-math-agents/pull/76426>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25160026>)
