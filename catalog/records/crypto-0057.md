# The cost of replicating VOLE keys

Pseudorandom correlations · 2026-12-15 · Proposed bound

**Question.** Can one sparse LPN distribution suffice for c/0057 and c/0058, and how many independent keys must adaptive evaluators read?

**Result.** For q scalar choices and M independent multipliers, the submission proposes respective expected read bounds of at least Mq and M(q − 1) distinct keys up to negligible loss.

**Verification.** Under review. The specialization assumes one multiplier per pair and consistent repeated labels. Lean checks finite lemmas. The security reduction, conditional redraw and correlated-key compression remain open.

**Method and credit.** Lawrence Roy introduced the construction. Ishai, Krawczyk and Rabin give the replication formulation. Sarvesh Kapre directed the investigation. OpenAI Codex developed the sparse LPN specialization and lower bound arguments.

## Sources

- [Original question](<https://aicr.info/c/0057/>)
- [GitHub PR #324](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/324>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/c7b93eaf0172d8801ee99d112ac7bc16a5a9f560/c/0057/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/c7b93eaf0172d8801ee99d112ac7bc16a5a9f560/c/0057/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/c7b93eaf0172d8801ee99d112ac7bc16a5a9f560/c/0057/latex/proof.tex>)
- [Lean · ReadCost.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/c7b93eaf0172d8801ee99d112ac7bc16a5a9f560/c/0057/lean/ReadCost.lean>)
- [Roy’s construction](<https://eprint.iacr.org/2022/192>)
- [Ishai, Krawczyk and Rabin, Corollary B.1](<https://eprint.iacr.org/2026/1355>)
- [Braun et al.](<https://eprint.iacr.org/2025/1644>)
- [Question 0058](<https://aicr.info/c/0058/>)
- [Earlier research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/222736026accd6aff16b487ef5f7dd6b69456840/c/0057/pdf/proof.pdf>)
- [Earlier checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/222736026accd6aff16b487ef5f7dd6b69456840/c/0057/check.py>)
- [Earlier source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/222736026accd6aff16b487ef5f7dd6b69456840/c/0057/latex/proof.tex>)
