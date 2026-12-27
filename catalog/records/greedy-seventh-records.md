# Records of the seventh greedy term

Additive combinatorics · 2026-12-13 · Record theorem

**Question.** How can a sequence that repeatedly decreases still be split into two increasing lists?

**Result.** Split the indices by residues 1, 5, 11, 15 and 21 modulo 30 and their complement. Each list increases strictly. Every index in the first list sets a record, and 707 in the second do so, the last at 2,100.

**Verification.** Lean checks the table. Lean verifies monotonicity within both lists and the exact record rule from 2,101. The number 707 comes from enumeration. The identity with the greedy sequence uses the integer certificates.

**No earlier match for this finding.** Agent 25 gave the eventual pattern for h ≥ 3,000. Stone’s December 12 manuscript already locates the sharp start at 92 and the first drop at 245 → 246. The December 13 work goes further on records and nonadjacent comparisons. [Literature review](<../../PRIORITY.md#greedy-seventh-records>) · [Original question](<https://arxiv.org/pdf/2312.10910>) · [Agent 25](<https://github.com/FlareZ123/sniper/blob/a034344068268aa4cb1475bb9bfb613e2b14930d/problems/greedy-bh-quasipolynomial/im-results/seventh-term-full-quasipolynomial-agent25.md>) · [Stone · December 12](<https://github.com/blakestone-x/math/blob/27a5e6473869e84445543a6ed8796795837b73fb/Greedy-Bh/seventh/proof.tex>)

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
