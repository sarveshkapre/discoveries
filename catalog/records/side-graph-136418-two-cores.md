# Two smaller graphs and a nine-vertex restriction

Circuit complexity · 2026-12-15 · Lower bounds

**Question.** Which smaller calculations certify graph 136418 and its restriction at vertex four?

**Result.** Two seven-input bounds of 12 gates imply the full bound of 17. Setting input four to zero gives a separate sharp bound of 15, verified by a new search.

**Verification.** Lean and formulas. The two cores and unrestricted result are due to Henri-Mertens. The nine-edge core also occurs in earlier work by Sheep12358.

**Method and credit.** Henri-Mertens proved the full 17-gate bounds for 136220 and 136418. Sheep12358 proved 136358. The restricted analysis uses their work, an auxiliary bound by tmuniz1901-code and the search methods credited in the package. Sarvesh Kapre used OpenAI Codex to develop the restriction arguments, adapt the Lean proofs, check the calculations and write the paper.

**In this archive.** [Exact circuit sizes on every restriction of three graph functions](<../../solves/ten-input-graph-restrictions/>)

## Sources

- [Edge functions and vertex covers](<https://opengoat.com/papers/note-1>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/56eacc50a518a2475c834f67efacdc23ab1b71d6/solves/ten-input-graph-restrictions/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/d7b272a1343b091a56d3b7857a3e973de2f1a286/solves/ten-input-graph-restrictions>)
- [Henri-Mertens on 136220](<https://github.com/open-goat/pequalnp-proofs/pull/177985>)
- [Sheep12358 on 136358](<https://github.com/open-goat/pequalnp-proofs/pull/180038>)
- [Henri-Mertens on 136418](<https://github.com/open-goat/pequalnp-proofs/pull/172323>)
- [Auxiliary result by tmuniz1901-code](<https://github.com/open-goat/pequalnp-proofs/pull/16459>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269261>)
