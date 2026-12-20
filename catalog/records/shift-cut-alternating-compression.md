# Alternating compression for overlapping windows

Extremal combinatorics · 2026-12-12 · Formal proof

**Question.** Can an arbitrary binary rule on words be made monotone in alternating directions without losing accepted words or directed cut score?

**Result.** For every positive finite alphabet size and every window length, compression preserves the number of accepted words and never decreases the one-to-zero shift count. All words, including repeats, are allowed.

**Verification.** Lean-checked finite theorem. Shift.alternating_compression gives no reduction from all compressed rules to the centered family. Preprint v2 has no external review or claim of historical priority.

**Method and credit.** Compress opposite sections of the two windows together. The one-coordinate offset leaves both windows with the same rule. Flin et al. used monotonicity to restrict their search. Sarvesh Kapre directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the preprint.

**In this archive.** [Nested cutoffs for one-round cycle coloring](<../../solves/nested-cycle-cuts/>)

## Sources

- [Preprint v2](<https://github.com/sarveshkapre/discoveries/blob/782cc696fd540a3193335755c70438e5bc74dbb6/solves/nested-cycle-cuts/paper.pdf>)
- [Lean proof package](<https://github.com/sarveshkapre/discoveries/tree/782cc696fd540a3193335755c70438e5bc74dbb6/solves/nested-cycle-cuts>)
- [Majer and Novaga, equations (1)–(2)](<https://arxiv.org/abs/2604.14671v2>)
- [Flin et al., 2-Coloring Cycles in One Round](<https://arxiv.org/abs/2603.04235v2>)
- [Earlier preprint v1](<https://github.com/sarveshkapre/discoveries/blob/4a9357897dd69d2e9802489aa3e67d0f0a279989/solves/nested-cycle-cuts/paper.pdf>)
- [Hexagon preprint](<https://hexagonmath.org/2612.02739v1>)
