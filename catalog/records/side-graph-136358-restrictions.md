# From twelve masks to 190

Circuit complexity · 2026-12-15 · Exact circuit size

**Question.** Which bounds in the proof of graph 136358 work on a whole face of the input cube?

**Result.** All 190 distinct masks give sharp lower bounds. Of the original twelve, three need 15 gates, four need 14, two need 13, two need 12 and one needs 11.

**Verification.** Lean and formulas. The other 178 masks occur inside the search. Sheep12358 proved the unrestricted bound.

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
