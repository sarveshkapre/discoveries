# An address bound with two exceptional matchings

Combinatorics · 2026-12-15 · Circuit bounds

**Question.** Can a relabeling help even with two arbitrary matchings?

**Result.** For powers of two N ≥ 16,384, a separate construction gives a completion of cost at most 4N + 3N/8 + O(√N). The explicit bound at 16,384 is 73,400 gates.

**Verification.** Proof and computation. The universal address bound uses a written proof. The checker tested every legal input of one 73,189-gate circuit at N = 16,384.

**Method and credit.** pjscruggs proposed the family, threshold and tree alignment. Jonathan McCaffrey described compilation by sheet. The mixed cuts adapt JunhongLimQ’s circuits and partner wire. The extension uses seven oriented inputs and changes the forest to find a usable circuit. Sarvesh Kapre is the author. OpenAI ChatGPT and OpenAI Codex assisted the initial study. OpenAI Codex developed the seven-cycle extension, wrote the code and Lean proofs and drafted the manuscript.

**In this archive.** [Seven observed cycles admit a small circuit completion](<../../solves/matching-block-completions/>)

## Sources

- [Degree-five problem](<https://github.com/open-goat/pequalnp-proofs/discussions/33154>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/8a2d2e1b86c50fb921e90715d70db49734915e07/solves/matching-block-completions/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/fe1ec8a2b620e5648e868ab74191194ffbda2d65/solves/matching-block-completions>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25649745>)
