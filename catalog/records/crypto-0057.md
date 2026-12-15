# The cost of replicating VOLE keys

Pseudorandom correlations · 2026-12-13 · Proposed bound

**Question.** Can a sparse LPN assumption yield pseudorandom correlation functions under the two query models in c/0057 and c/0058? How many independent keys does the replication method require?

**Result.** With one scalar per key pair and consistent answers on repeated labels, the note proposes a four-key specialization over F₄/F₂. For q scalar choices it argues that replication with a fixed sender projection needs at least q independent keys.

**Verification.** Public fork · finite checks only. The finite examples check the four-key identities, small projections, resampling and conditional agreement. Both questions remain open. The setup convention, general reduction, lower bounds and priority await independent review.

**Method and credit.** Lawrence Roy introduced the construction. Ishai, Krawczyk and Rabin give the replication formulation. Sarvesh Kapre directed the investigation. OpenAI Codex developed the sparse LPN specialization and lower bound arguments.

## Sources

- [Original question](<https://aicr.info/c/0057/>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/222736026accd6aff16b487ef5f7dd6b69456840/c/0057/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/222736026accd6aff16b487ef5f7dd6b69456840/c/0057/check.py>)
- [Question 0058](<https://aicr.info/c/0058/>)
- [Braun et al.](<https://eprint.iacr.org/2025/1644>)
- [Roy](<https://eprint.iacr.org/2022/192>)
- [Ishai, Krawczyk and Rabin](<https://eprint.iacr.org/2026/1355>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/222736026accd6aff16b487ef5f7dd6b69456840/c/0057/latex/proof.tex>)
