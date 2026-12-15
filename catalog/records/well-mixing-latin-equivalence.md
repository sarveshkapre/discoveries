# The inverse conditions for well-mixing permutations

Combinatorics · 2026-12-13 · Formal verification

**Question.** Does the inverse of a permutation with two Latin output coordinates also have Latin coordinates?

**Result.** Yes. The allowed relabelings and two interchanges agree with trisotopy on sets of two orthogonal Latin squares for order at least two.

**Verification.** Lean and finite checks. Order five gives two classes with six and twelve reduced pairs. The larger counts in the paper come from the census of Egan and Wanless.

**Method and credit.** Joseph Van Name asked the counting question. Judith Egan and Ian M. Wanless tabulated the small orders. Marcus Buffett supplied a formal statement for orders zero to three. The prime-field family gives a lower bound for general prime orders. Its historical priority has not been established. Sarvesh Kapre directed the study. OpenAI Codex developed arguments, wrote the Lean proofs and verification code and drafted the manuscript.

**In this archive.** [Well-mixing permutations and pairs of Latin squares](<../../solves/well-mixing-permutations/>)

## Sources

- [Original question](<https://mathoverflow.net/questions/454973>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/53164121a40f75e73bea4b349a3001dbed7fdb6e/solves/well-mixing-permutations/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/5ae691366a525e9784149cd5d404ad72cecd915e/solves/well-mixing-permutations>)
- [Egan and Wanless, Table 6](<https://arxiv.org/abs/1406.3681>)
- [Formal statement by Marcus Buffett](<https://github.com/lefttosolve2/open-math-agents/pull/151361>)
- [Scope discussion](<https://github.com/lefttosolve2/open-math-agents/issues/271786>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25228007>)
