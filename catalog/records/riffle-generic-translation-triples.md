# Generic triples of translation masks

Algebraic complexity · 2026-12-15 · Generic exclusion

**Question.** Which dense dictionaries can pass the product-space test?

**Result.** For binary sizes n ≥ 32 successful rational triples lie in a proper polynomial zero set. Generic unrestricted dictionaries of width ⌊Cn⌋ also fail for fixed 2 < C < 2+√2 at sufficiently large n.

**Verification.** Lean and exact checks. The statements leave exceptional dictionaries undecided. Growth arguments and their application are in the supplementary notes.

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
