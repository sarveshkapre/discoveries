# A common attachment vertex and the limiting proportion of sustainable trees

Spectral graph theory · 2026-12-26 · Research result

**Question.** What proportion of unlabelled unrooted trees allow every edge to be replaced without decreasing the spectral radius?

**Result.** The limiting proportion is 1 − ρ, about 66.17%, where ρ is Otter’s radius. Almost every tree has one best vertex for all nontrivial connected rooted attachments.

**Verification.** Written spectral and counting proofs with block, walk and recovery lemmas checked in Lean. Author preprint. Candidate solution of Open Problem 6.3 from Bencs, van Dijk and Guo, arXiv:2610.17078v1. The earlier Omega Institute public working notes (trureturing issue 20211) give the leaf bijection and positive lower limit. The manuscript proves a common attachment result for all finite connected graphs, the exact limiting fraction and a geometric limit for the number of deletions. Lean checks the block algebra, the integer comparison for walk counts, and the first-return recovery step. It does not verify the complete spectral or counting argument. No claim of peer review or priority.

**No earlier match for this finding.** Bencs, van Dijk and Guo proposed this value and proved an upper limit of 1 − ρ². TruReTuring already gave a positive lower limit and a reduction. The proof for the exact limit controls both error terms in that reduction. [Literature review](<../../PRIORITY.md#sustainable-trees>) · [Original question](<https://arxiv.org/abs/2610.17078v1>) · [Earlier reduction](<https://github.com/the-omega-institute/trureturing/issues/20211>) · [Proof files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/sustainable-trees>)

**Method and credit.** Sarvesh Kapre directed the investigation and approved the preprint. OpenAI Codex developed the arguments, wrote the Lean proofs and checks, and drafted the paper under the author’s direction.

**In this archive.** [A common attachment vertex and the limiting proportion of sustainable trees](<../../solves/sustainable-trees/>)

## Sources

- [Bencs, van Dijk and Guo, Open Problem 6.3](<https://arxiv.org/abs/2610.17078v1>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/sustainable-trees/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/sustainable-trees>)
- [Paper and references](<https://sarveshkapre.com/papers/sustainable-trees/>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.attachment-vertex-sustainable-trees>)
