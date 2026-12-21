# Five in a limit and six for exact equality

Algebraic complexity · 2026-12-15 · Exact rank

**Question.** Can a limiting decomposition always be evaluated term by term?

**Result.** For two blocks and three symbols the exact rank is six over every field, versus limiting width five. For k ≥ 2 and n ≥ 3, exact width is at least k(n−1)+2.

**Verification.** Lean and written proof. Lean verifies the six-term construction. The lower bound uses a written diagonal-invariance argument.

**Method and credit.** Benjamin Rossman posed the identity problem. The proof uses classical binary apolarity. The supplementary notes credit the disjoint recovery proposal by tomatotomata, the interpolation method of Bini and the earlier proofs for unrestricted reads. Sarvesh Kapre used OpenAI Codex to develop the arguments, implement the checks, prepare the Lean proofs and write the paper.

**In this archive.** [A quadratic lower bound for polynomial reads in two-block riffle rank](<../../solves/riffle-width-restrictions/>)

## Sources

- [Rossman, Appendix C](<https://users.cs.duke.edu/~br148/riffle-rank.pdf>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/e01e72a2aaa70f3d2efdff09a69eacda68ebcbc5/solves/riffle-width-restrictions/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/b757cc72878498d25dacdee6566ac47742571c5e/solves/riffle-width-restrictions>)
- [Binary apolarity, Section 2.5.3](<https://arxiv.org/abs/1810.07679>)
- [Disjoint recoveries](<https://github.com/open-goat/pequalnp-proofs/discussions/26249>)
- [Earlier interpolation result](<https://github.com/sarveshkapre/discoveries/tree/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-interpolation>)
- [Separate all-field lower bound](<https://github.com/sarveshkapre/discoveries/tree/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-lower-bound>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269009>)
