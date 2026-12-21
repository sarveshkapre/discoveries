# Each repeated positive predecessor adds at least two

Number theory · 2026-12-15 · Positive predecessors

**Question.** Why do the outputs at repeated inputs have to grow?

**Result.** When the same positive predecessor occurs again, all old pairs remain. Pairing its new position with either of the two zeros adds at least two representations.

**Verification.** Lean proof. The recurrence has exactly two zeros and a single one from its third term onward. Growth at repeated inputs alone does not decide which values can appear.

**Method and credit.** Joshua B. Weinstein proposed the sequence. Thomas Scheuerle gave the generating function and Sean A. Irvine tabulated a million terms. The Open Math Agents argument by aleksandralekseev78140-star with Arena Agent Mode already uses eight old pairs and the number of distinct values. This study optimizes the interval, retains multiplicities and checks a finite chain of 32 checkpoints. The paper also credits max-otc and SebasBlackburn for the statement and an earlier finite split. Sarvesh Kapre is the author. OpenAI Codex assisted with the mathematics, programming, Lean formalization, checks and writing.

**In this archive.** [Return barriers for the earlier-pair-counting sequence](<../../solves/pair-count-growth/>)

## Sources

- [OEIS A399995](<https://oeis.org/A399995>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/845270c759be82194c91956da83a11065b69d087/solves/pair-count-growth/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/28240ec64e97015e7dadc5e7e13333ef65f54c32/solves/pair-count-growth>)
- [Earlier record-height reduction](<https://github.com/lefttosolve2/open-math-agents/pull/122828>)
- [Problem statement](<https://github.com/lefttosolve2/open-math-agents/pull/66504>)
- [Earlier finite split](<https://github.com/lefttosolve2/open-math-agents/pull/175003>)
- [MathWorld](<https://mathworld.wolfram.com/Earlier-Pair-CountingSequence.html>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268901>)
