# Uniform Bounds and the First Oscillation in Greedy Bₕ[g] Sequences

Number theory · 2026-12-19 · Number theory

**Question.** Grow a sequence from zero by taking the least larger integer that allows at most g representations of each sum of h terms. Ignore order and allow repeated terms. As h increases, when does the sixth positive term divided by h⁵ converge?

**Result.** The normalized sixth term converges exactly for g equal to 1, 2, 3, 8, 10, 11 or 20. At every other positive multiplicity there are two distinct subsequential limits. At any fixed position, one polynomial for each residue class eventually describes the terms. A common period grows at most linearly in g and the starting threshold at most quadratically. The fourth term already requires both orders of growth.

**Verification.** Computer-assisted proof. Python exact arithmetic and C++20 enumeration check collision transfers, residue classes, heights and bounds. The general argument is in the manuscript. Author preprint.

**No earlier match for this finding.** The ordinary greedy sequence allows one representation. Agent 25 and Stone give earlier formulas in that case. The contribution here is the classification as the representation allowance g varies, including six further convergent cases. [Literature review](<../../PRIORITY.md#greedy-uniform-bounds>) · [Original question](<https://doi.org/10.37236/12977>) · [Agent 25](<https://github.com/FlareZ123/sniper/blob/fcc40a9acaf1bc098c258edaca5a699d321d5379/problems/greedy-bh-quasipolynomial/im-results/eventual-quasipolynomial-agent25.md>) · [Stone · sixth term](<https://github.com/blakestone-x/math/blob/395f89248769046c3e8198687675fdbba997182d/Greedy-Bh/sixth/proof.tex>)

**Method and credit.** The paper relates the multiplicity bounds to earlier formulas of Nathanson and O’Bryant and to earlier computations for sums with unique representations. Sarvesh Kapre directed the research and reviewed the code. OpenAI Codex assisted with the arguments, computations, code and writing. The author takes responsibility for this work.

**In this archive.** [Uniform Bounds and the First Oscillation in Greedy Bₕ\[g\] Sequences](<../../solves/greedy-uniform-bounds/>)

## Sources

- [Background](<https://doi.org/10.37236/12977>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/b50621535044f475f8e5824868b74b89d3a6508d/solves/greedy-uniform-bounds/paper.pdf>)
- [Verification code](<https://github.com/sarveshkapre/discoveries/tree/35e597678e93bb4356223b18993a1b50b83183c4/solves/greedy-uniform-bounds/proof>)
