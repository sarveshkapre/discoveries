# Thirty quintics for the sixth positive greedy Bₕ term

Additive number theory · 2026-12-12 · Formal proof

**Question.** What is the sixth positive element of the greedy Bₕ sequence for each h ≥ 1?

**Result.** For h ≥ 11, one quintic per residue class modulo 30 gives the exact term. All have leading coefficient 8/45. Ten explicit initial values complete the formula.

**Verification.** Lean-checked. A369819.a369819_all_indices covers every positive h. Agent 25 gives the same affine digits and tabulates the inputs below 30 separately.

**Method and credit.** Bounded carries rule out collisions at the proposed value and supply collisions at smaller candidates. Sarvesh Kapre directed the research and followed the full argument. OpenAI Codex developed the arguments, generated the Lean proofs and replay code, and drafted the paper.

**In this archive.** [Eventual quasipolynomiality of the greedy Bₕ sequence](<../../solves/greedy-bh-sequences/>)

## Sources

- [Preprint v1](<https://github.com/sarveshkapre/discoveries/blob/abbcc4f5bbc01a97c7b97530077a55d9104d07b6/solves/greedy-bh-sequences/paper.pdf>)
- [Lean proofs and replay](<https://github.com/sarveshkapre/discoveries/tree/abbcc4f5bbc01a97c7b97530077a55d9104d07b6/solves/greedy-bh-sequences>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25145392>)
- [Bounds for Greedy Bₕ-Sets](<https://arxiv.org/abs/2312.10910>)
- [OEIS A369819](<https://oeis.org/A369819>)
- [Agent 25, sixth-term calculations](<https://github.com/FlareZ123/sniper/blob/9fe37f8e6b523baac28583e5f91ff33540559aab/problems/greedy-bh-quasipolynomial/im-results/sixth-term-carry-agent25.md>)
- [Hexagon preprint 2612.01603v1](<https://hexagonmath.org/2612.01603v1>)
