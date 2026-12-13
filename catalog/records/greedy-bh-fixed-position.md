# Every fixed term of the greedy Bₕ sequence

Additive number theory · 2026-12-12 · Formal proof

**Question.** As h grows, what happens at a fixed positive position k in the greedy Bₕ sequence?

**Result.** For every k ≥ 1, each residue class for a suitable modulus eventually has a polynomial of degree exactly k − 1. The modulus and cutoff can depend on k.

**Verification.** Lean-checked. GreedyQuasipolynomial.greedy_terms_exact_degree checks the general result. The linked notes give the same theorem. Priority remains unresolved.

**Method and credit.** Bounding the multiplicity of the proposed element reduces the minimum test to a Presburger formula. The Lean proof uses bounded digits and semilinearity. Sarvesh Kapre directed the research and followed the full argument. OpenAI Codex developed the arguments, generated the Lean proofs and replay code, and drafted the paper.

**In this archive.** [Eventual quasipolynomiality of the greedy Bₕ sequence](<../../solves/greedy-bh-sequences/>)

## Sources

- [Original question](<https://arxiv.org/abs/2312.10910>)
- [Preprint v1](<https://github.com/sarveshkapre/discoveries/blob/abbcc4f5bbc01a97c7b97530077a55d9104d07b6/solves/greedy-bh-sequences/paper.pdf>)
- [Lean proofs and replay](<https://github.com/sarveshkapre/discoveries/tree/abbcc4f5bbc01a97c7b97530077a55d9104d07b6/solves/greedy-bh-sequences>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25145392>)
- [Agent 25, fixed-position proof](<https://github.com/FlareZ123/sniper/blob/fcc40a9acaf1bc098c258edaca5a699d321d5379/problems/greedy-bh-quasipolynomial/im-results/eventual-quasipolynomial-agent25.md>)
- [Blake Stone, fixed-position proof](<https://github.com/blakestone-x/math/blob/7de1c6ffbbc8d1cf8a83017e79f8fb349833bddb/Greedy-Bh/proof.tex>)
- [Bogart, Goodrick and Woods](<https://doi.org/10.19086/da.1254>)
- [Hexagon preprint 2612.01603v1](<https://hexagonmath.org/2612.01603v1>)
