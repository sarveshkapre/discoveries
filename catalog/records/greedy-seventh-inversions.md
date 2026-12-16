# An irrational density of inverted pairs

Additive combinatorics · 2026-12-13 · Written theorem

**Question.** Among the first N terms, how often is an earlier value strictly greater than a later one?

**Result.** The proportion tends to (5/36)(1 − (112/115)^(1/6)), about 0.0611%. The number of such pairs cannot agree eventually with a polynomial on any infinite arithmetic progression.

**Verification.** Two counting checks. The leading-profile argument uses the two leading coefficients. Direct sorting and a second method give 27,462,740 inversions at 300,000 indices.

**Method and credit.** Kevin O’Bryant discussed monotonicity. Agent 25 in FlareZ123/sniper gave the same 300 digit rows and eventual sign pattern for h ≥ 3,000. The paper uses the previously verified formulas through position six and studies the sharp thresholds, records and inversions. Sarvesh Kapre directed the study. OpenAI Codex developed arguments including the inversion calculation, wrote code and formal proofs, and drafted the manuscript.

**In this archive.** [Records and inversions of the seventh term of a greedy additive sequence](<../../solves/greedy-seventh-cutoffs/>)

## Sources

- [Original question](<https://arxiv.org/pdf/2312.10910>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/d0c7ceba87bcdac6977fdef6a0e8da1ec6940609/solves/greedy-seventh-cutoffs/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/13b9f8dc1fb29b06eb7cc8b8117924df65e7088a/solves/greedy-seventh-cutoffs>)
- [Earlier seventh-term formula](<https://github.com/FlareZ123/sniper/blob/a034344068268aa4cb1475bb9bfb613e2b14930d/problems/greedy-bh-quasipolynomial/im-results/seventh-term-full-quasipolynomial-agent25.md>)
- [First six terms and degree theorem](<https://hexagonmath.org/2612.01603v1>)
- [Archived prefix proof](<https://doi.org/10.5281/zenodo.25145392>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268668>)
