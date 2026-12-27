# Connected play can cost arbitrarily many colors

Graph theory · 2026-12-15 · Graph coloring games

**Question.** Can connected play require at least two extra colors, even on a corona product?

**Result.** For each fixed nonempty H, the connected number on these coronas is n + 1. The ordinary number is bounded by a constant depending only on the order of H.

**Verification.** Proof and computation. The paper gives the two strategies. Six Lean files cover individual lemmas. Simulated game traces serve as checks. No monotonicity assumption is needed.

**No earlier match for this finding.** Hollom’s example separates four from five. Mesarič Štesl showed the opposite difference can grow without bound. Her Question 1 asks about the reverse direction. This family gives an unbounded gap in that direction with Alice starting. [Literature review](<../../PRIORITY.md#connected-game-corona-gap>) · [Original question](<https://arxiv.org/html/2610.29650v1#S4>) · [Hollom](<https://doi.org/10.1016/j.dam.2024.01.007>) · [Formal argument](<https://github.com/sarveshkapre/discoveries/tree/4dd0054f2664a38c897c30fef845dd52d868bae0/solves/connected-coloring-game>)

**Method and credit.** Daša Mesarič Štesl posed both questions and developed the crown and parity arguments for related games. Lawrence Hollom gave the earlier four-versus-five example. The added neighbors allow Alice to reserve colors before engaging the crown, while the even attachments preserve Bob’s connected replies. Sarvesh Kapre is the author. OpenAI Codex assisted with the construction, proof strategies, formalization, code, prior-work checks and writing.

**In this archive.** [An unbounded cost of connected play in the graph coloring game](<../../solves/connected-coloring-game/>)

## Sources

- [Mesarič Štesl, Question 1](<https://arxiv.org/html/2610.29650v1#S4>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/2efcb065c5ff442a6e8d9b4aad894b962ae2ec58/solves/connected-coloring-game/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/4dd0054f2664a38c897c30fef845dd52d868bae0/solves/connected-coloring-game>)
- [Crown and parity arguments](<https://arxiv.org/abs/2610.29650v1>)
- [Hollom’s example](<https://doi.org/10.1016/j.dam.2024.01.007>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25267816>)
