# Classification of maximizing three-sector step pairs

Graph theory · 2026-12-12 · Written theorem

**Question.** How many inequivalent step pairs realize the maximum order at fixed positive sector diameter k?

**Result.** Up to interchanging the steps and multiplying both by a unit, there is one maximizing pair for k congruent to 0, 1 or 2 modulo 4, and two for k congruent to 3 modulo 4. For k = 4s + r the pairs are (1,−(k+2p)) with p = s+1, and additionally p = s+2 if r = 3.

**Verification.** Written proof. Lean verifies the maximum for every radius and the proposed even-radius generators. The classification of all maximizing pairs has a written proof. An independent program checked the exact radii of 1,875 pairs through k = 1,500.

**Method and credit.** Source of the question or construction — Dalfó, Fiol and Reyes, Conjecture 2.3. Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [Sharp orders for three-quarters circulant digraphs](<../../solves/three-sector-circulants/>)

## Sources

- [Original question](<https://arxiv.org/abs/2609.33718>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/three-sector-circulants/paper.pdf>)
- [Lean proof and replay](<https://github.com/sarveshkapre/discoveries/tree/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/three-sector-circulants>)
- [Separate work on Conjecture 2.4](<https://github.com/the-omega-institute/trureturing/pull/11317>)
- [Hexagon preprint 2612.02286v1](<https://hexagonmath.org/2612.02286v1>)
