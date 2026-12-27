# The vertex formulation of Erdős 580 at orders 32 and 33

Graph theory · 2026-12-15 · Orders 32 and 33

**Question.** Does every qualifying 32- or 33-vertex graph contain all trees on at most 16 vertices?

**Result.** Yes. Of 19,320 types, 1,831 reach the high-vertex search. All 15,337 tree and cycle cases close.

**Verification.** Computer-assisted proof. The bound counts tree vertices. The search uses sorted degrees, shared neighbors and a longest exterior path.

**No earlier match for this finding.** Jain covered 25 and Marquez Rivera covered 27. Zhao’s theorem handles sufficiently large orders without a cutoff here. This extends the finite range by six. It leaves the general question and the stronger edge bound outside the claim. [Literature review](<../../PRIORITY.md#tree-vertex-32-33>) · [Original question](<https://www.erdosproblems.com/580>) · [Marquez Rivera, through 27](<https://github.com/bmr3/Erdos580Public/tree/77e1c7857e60249344d0968e4852c96af2d2acd6>) · [Jain, through 25](<https://doi.org/10.5281/zenodo.24768994>) · [Zhao](<https://doi.org/10.37236/514>)

**Method and credit.** This proof builds on Bruno Marquez Rivera’s reductions and the Erdős–Sós theorem. Zeraoulia, Marshall, Jain and Marquez Rivera had already reported finite results through 19, 21, 25 and 27, respectively. The separate note through 21 is a reconstruction. Sarvesh Kapre used OpenAI Codex to develop the argument, implement and replay the searches, formalize the supporting lemmas and draft the manuscript.

**In this archive.** [The vertex formulation of Erdős problem 580 at orders 28 through 33](<../../solves/erdos-tree-orders/>)

## Sources

- [Erdős 580](<https://www.erdosproblems.com/580>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/1476199e200714f06ade60756a5801f1e922d593/solves/erdos-tree-orders/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/7b828ca48b79d3bcec9910a2145bc0064c4ba86f/solves/erdos-tree-orders>)
- [Marquez Rivera through 27](<https://github.com/bmr3/Erdos580Public/tree/77e1c7857e60249344d0968e4852c96af2d2acd6>)
- [Earlier finite results](<https://www.erdosproblemaday.com/day/580-trees-in-half-dense-graphs-every-n-up-to-27-lean-proof-rebuilt>)
- [Riordan and Scott](<https://arxiv.org/abs/2609.15893v3>)
- [Piguet and Stein](<https://arxiv.org/abs/0712.3382>)
- [Erdős–Gallai bound](<https://arxiv.org/abs/1704.02866>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268390>)
