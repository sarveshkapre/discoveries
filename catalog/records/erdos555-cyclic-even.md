# The exact period for avoiding even cycles on a circle

Graph theory · 2026-12-15 · Cyclic colorings

**Question.** How large can a translation-invariant coloring be if one even cycle length is forbidden?

**Result.** The excess over 2k + 1 has least period lcm(1,…,L)/2 for every even L ≥ 6. It vanishes at length four. Eight finite cases cover 330,446 assignments.

**Verification.** Proof and computation. A divisor formula gives the minimum palette and every named count. The symmetry restriction is essential. Six Lean modules verify component lemmas.

**Method and credit.** Alspach, Bendit and Maitland proved the even-cycle theorem for abelian Cayley graphs used in the reduction. The vector-space case uses Khare’s covering result. Ten finite checks reproduce constructions of Dzido, Nowik and Szuca. Sarvesh Kapre is the author. OpenAI Codex assisted with the derivations, formalization, programming, literature checks and writing.

**In this archive.** [The exact period of the largest cyclic coloring avoiding an even cycle](<../../solves/erdos555-even-cycles/>)

## Sources

- [Erdős problem 555](<https://www.erdosproblems.com/555>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/5982906bf0e2764bfe3a98c999104eef07266c01/solves/erdos555-even-cycles/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/576064e1e4db5dcb2fd3e4a1c999f172295aaa81/solves/erdos555-even-cycles>)
- [Pancyclicity theorem](<https://doi.org/10.1002/jgt.21708>)
- [Subspace covers](<https://arxiv.org/abs/0803.2746>)
- [Even-cycle constructions](<https://www.combinatorics.org/ojs/index.php/eljc/article/download/v12i1n13/pdf/>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268388>)
