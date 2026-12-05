# Two fixed rows force 29 gates

Circuit complexity · 2026-11-26 · Partial result

**Question.** Can 28 gates suffice on the six-row grid if two standard row outputs stay live?

**Result.** A written reduction and two finite searches show that any 28-gate solution would have to rebuild or disconnect at least five standard rows.

**Verification.** Documented.

**Method and credit.** Kapre used Codex to test a 28-gate layout against the grid proposed by Amritpal Nijjar. It rejected all 153 maximal negative inputs and missed three of the 24 required pairs. A 29-gate reference passed all 177 tests. Nijjar’s edit recovered two of the three pairs. The two-live-row lower bound concerns a class of possible repairs.

## Sources

- [Research guide](<https://sarveshkapre.com/projects/p-vs-np/grid-replay/>)
- [Two-row reduction, certificates and replay](<https://github.com/sarveshkapre/pequalnp-proofs/blob/a84336a1320eb29fb8a22c35ff7bd2ed54da5c5f/work/plane-matching/row-cut/two-live/README.md>)
- [Problem source](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19905319>)
- [Lean artifact](<https://github.com/sarveshkapre/pequalnp-proofs/blob/a84336a1320eb29fb8a22c35ff7bd2ed54da5c5f/work/plane-matching/row-cut/GuardRestriction.lean>)
- [Original problem](<https://pequalnp.com/desk/row?gap=L-meta-8277>)
- [Public result](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19928951>)
- [Related result](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19908630>)
- [Related result](<https://github.com/open-goat/pequalnp-proofs/discussions/22682#discussioncomment-19909709>)
- [Lean proof](<https://github.com/sarveshkapre/pequalnp-proofs/blob/6309e7c129f4f3e95affe3f853e322450e8bcdf1/research/L-meta-8277/L_meta_8277_side_witness.lean>)
- [Replay](<https://github.com/sarveshkapre/pequalnp-proofs/blob/6309e7c129f4f3e95affe3f853e322450e8bcdf1/research/L-meta-8277/README.md#which-internal-gates-must-turn-on>)
- [Original near miss and reference layout](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19905957>)
- [Grid circuits at the tested revision](<https://github.com/sarveshkapre/pequalnp-proofs/tree/57390b5251bba2f7382843c0d8d0fdb61f2f3e2c/research/L-meta-8277>)
