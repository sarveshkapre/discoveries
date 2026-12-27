# Three-by-three matching needs 14 monotone gates

Circuit complexity · 2026-11-26 · Research result

**Question.** What is the smallest two-input AND/OR circuit deciding whether a three-by-three bipartite graph has a perfect matching?

**Result.** A computer-assisted lower bound matches the known 14-gate construction on all 512 graphs. Lean checks the upper bound and the gate-elimination lemmas.

**Verification.** Documented.

**No earlier match for this finding.** On November 26 conrad-strughold excluded at most three AND gates. Kapre posted the full monotone lower bound at 20:22 UTC. A second full report from pjscruggs followed at 23:04. Lean checks the construction and elimination lemmas. Enumeration supplies the lower bound. [Literature review](<../../PRIORITY.md#pnp-guide-matching-three>) · [Original question](<https://github.com/open-goat/pequalnp-proofs/discussions/21642>) · [Earlier restricted case](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19925884>) · [Kapre’s report](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19932334>) · [pjscruggs’s report](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19935212>) · [Zigler · wider model](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19940945>)

**AI assistance.** The catalog has no result-specific disclosure.

**In this archive.** [The 14-gate minimum for three-by-three matching](<../../solves/matching-three/>)

## Sources

- [Research guide](<https://sarveshkapre.com/blogs/why-thirteen-gates-arent-enough/>)
- [Matching proof and both verifiers](<https://github.com/sarveshkapre/pequalnp-proofs/tree/ed4522394a157e751c48986f3ee9009a2f133e92/notes/matching-three-monotone>)
- [Problem source](<https://pequalnp.com/desk/row?gap=L-meta-17390>)
- [Lean artifact](<https://github.com/sarveshkapre/pequalnp-proofs/blob/ed4522394a157e751c48986f3ee9009a2f133e92/notes/matching-three-monotone/Frontier.lean>)
- [Original problem](<https://github.com/open-goat/pequalnp-proofs/discussions/21642>)
- [Public result](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19932334>)
