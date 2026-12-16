# Maximum order at every positive three-sector diameter

Graph theory · 2026-12-12 · Research result

**Question.** What maximum order can a cyclic two-step system have if the three signed sectors cover the group within k steps?

**Result.** For every integer k ≥ 1, the exact maximum order is floor((9k² + 22k + 9)/8). The construction reaches all residues at radius k and misses at least one at radius k − 1. The upper bound allows arbitrary step pairs.

**Verification.** Lean-checked. Lean verifies the maximum for every radius and the proposed even-radius generators. The classification of all maximizing pairs has a written proof. An independent program checked the exact radii of 1,875 pairs through k = 1,500.

**Method and credit.** Source of the question or construction — Dalfó, Fiol and Reyes, Conjecture 2.3. Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [Sharp orders for three-quarters circulant digraphs](<../../solves/three-sector-circulants/>)

## Sources

- [Original question](<https://arxiv.org/abs/2609.33718>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/three-sector-circulants/paper.pdf>)
- [Lean proof and replay](<https://github.com/sarveshkapre/discoveries/tree/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/three-sector-circulants>)
- [Separate work on Conjecture 2.4](<https://github.com/the-omega-institute/trureturing/pull/11317>)
- [Hexagon preprint 2612.02286v1](<https://hexagonmath.org/2612.02286v1>)
