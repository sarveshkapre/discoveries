# A six-fifths bound for witnessed rises

Combinatorics · 2026-12-13 · Growth bound

**Question.** How often can an earlier stretch of an arbitrary integer walk witness a rise, compared with the number of descents?

**Result.** There are at most six witnessed rises for every five descents. For Recamán’s sequence this gives limsup a(N)/N² ≤ 1/22 and a lower limiting proportion of subtractions of at least 5/11.

**Verification.** Lean and compiled search. The main computation uses native_decide. The frequency statement is a lower limit. The general conjecture W ≤ D remains open here.

**Method and credit.** Clément Chardine introduced the witness condition, the descent identity and the transfer theorem. AFTD obtained a four-thirds bound and a separate drawdown-two result. This paper leaves the general one-for-one conjecture open. Sarvesh Kapre directed the study. OpenAI Codex developed the arguments, wrote the new programs and formal proofs, and drafted the manuscript.

**In this archive.** [A six-fifths bound for witnessed rises and the growth of Recamán’s sequence](<../../solves/witnessed-rise-bound/>)

## Sources

- [Original question](<https://arxiv.org/abs/2612.03291>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/2603e09e13a5f0b110570d051211badcbb62172d/solves/witnessed-rise-bound/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/ee4fab56179b8a9608046deba53344b207512499/solves/witnessed-rise-bound>)
- [Chardine’s formalization](<https://github.com/eyusd/recaman-growth/tree/a4ead171af5be0f5cc199d4d7eadb16b3afcb75f>)
- [Four-thirds bound](<https://rainwangphy.github.io/aftd-platform/blog/2026-12-09-arxiv-2612-03291-3/>)
- [Drawdown two](<https://rainwangphy.github.io/aftd-platform/blog/2026-12-08-op-2872/>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269417>)
