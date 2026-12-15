# A factorial cube in the triangular-board recurrence

Combinatorics · 2026-12-13 · Replication

**Question.** What happens to the unique recurrence at the integer (4ⁿ−1)/3?

**Result.** The alternating bits give the cube of the factorial of ⌈n/2⌉, including n = 0.

**Verification.** Lean verified. The product is a specialization of prior formulas. The Lean theorem includes uniqueness.

**Method and credit.** Kurkov proposed the two identities. Peter Taylor and Max Alekseyev gave more general formulas in 2021 that already imply them. This note gives a direct explanation by block endpoints and a Lean verification of the algebra. Sarvesh Kapre directed the study. OpenAI Codex developed arguments, wrote the Lean proofs and verification code and drafted the manuscript.

**In this archive.** [Binary gaps and maximal rook placements on a triangle](<../../solves/rook-gap-products/>)

## Sources

- [Original question](<https://oeis.org/A290615>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/53164121a40f75e73bea4b349a3001dbed7fdb6e/solves/rook-gap-products/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/5ae691366a525e9784149cd5d404ad72cecd915e/solves/rook-gap-products>)
- [Peter Taylor’s cube formula](<https://mathoverflow.net/a/404182>)
- [Max Alekseyev’s gap product](<https://mathoverflow.net/a/405996>)
- [Partial sums by bit length](<https://mathoverflow.net/a/406085>)
- [Prior-work discussion](<https://github.com/lefttosolve2/open-math-agents/issues/266568>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25227894>)
