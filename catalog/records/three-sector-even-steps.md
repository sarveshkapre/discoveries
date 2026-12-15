# The prescribed extremal steps for even three-sector diameter

Graph theory · 2026-12-12 · Research result

**Question.** Do the steps in Dalfó, Fiol and Reyes’s Conjecture 2.3 attain maximum order at every positive even sector diameter?

**Result.** For k = 4s with s ≥ 1, order 18s² + 11s + 1 is attained by steps 1 and 18s² + 5s − 1. For k = 4s + 2 with s ≥ 0, order 18s² + 29s + 11 is attained by steps 1 and 18s² + 23s + 7. Both maxima use the paper’s three signed sectors.

**Verification.** Lean-checked. Lean verifies the maximum for every radius and the proposed even-radius generators. The classification of all maximizing pairs has a written proof. An independent program checked the exact radii of 1,875 pairs through k = 1,500.

**Method and credit.** Source of the question or construction — Dalfó, Fiol and Reyes, Conjecture 2.3. Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [Sharp orders for three-quarters circulant digraphs](<../../solves/three-sector-circulants/>)

## Sources

- [Original question](<https://arxiv.org/abs/2609.33718>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/three-sector-circulants/paper.pdf>)
- [Lean proof and replay](<https://github.com/sarveshkapre/discoveries/tree/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/three-sector-circulants>)
- [Separate work on Conjecture 2.4](<https://github.com/the-omega-institute/trureturing/pull/11317>)
- [Hexagon preprint 2612.02286v1](<https://hexagonmath.org/2612.02286v1>)
