# Two copies of Hollom’s graph joined by an edge

Graph theory · 2026-12-15 · Graph coloring games

**Question.** Can a bridge between two copies of the seven-vertex example enlarge the gap?

**Result.** Across all 28 endpoint choices up to exchanging the copies, both games need exactly five colors. The independent minimax checks resolved the earlier four-color timeouts.

**Verification.** Exact computation. The two traversals agree on all 28 bridges and 11 path coronas. The 50 saved candidates from the exploratory search are a sample.

**Method and credit.** Daša Mesarič Štesl posed both questions and developed the crown and parity arguments for related games. Lawrence Hollom gave the earlier four-versus-five example. The added neighbors allow Alice to reserve colors before engaging the crown, while the even attachments preserve Bob’s connected replies. Sarvesh Kapre is the author. OpenAI Codex assisted with the construction, proof strategies, formalization, code, prior-work checks and writing.

**In this archive.** [An unbounded cost of connected play in the graph coloring game](<../../solves/connected-coloring-game/>)

## Sources

- [Mesarič Štesl, Question 1](<https://arxiv.org/html/2610.29650v1#S4>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/2efcb065c5ff442a6e8d9b4aad894b962ae2ec58/solves/connected-coloring-game/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/4dd0054f2664a38c897c30fef845dd52d868bae0/solves/connected-coloring-game>)
- [Crown and parity arguments](<https://arxiv.org/abs/2610.29650v1>)
- [Hollom’s example](<https://doi.org/10.1016/j.dam.2024.01.007>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25267816>)
