# Maximum order at every positive three-sector diameter

Graph theory · 2026-12-12 · Research result

**Question.** What maximum order can a cyclic two-step system have if the three signed sectors cover the group within k steps?

**Result.** For every integer k ≥ 1, the exact maximum order is floor((9k² + 22k + 9)/8). The construction reaches all residues at radius k and misses at least one at radius k − 1. The upper bound allows arbitrary step pairs.

**Verification.** Lean-checked. Lean verifies the maximum for every radius and the proposed even-radius generators. The classification of all maximizing pairs has a written proof. An independent program checked the exact radii of 1,875 pairs through k = 1,500.

**No earlier solution found.** Lean4Human registered the two statements of Conjecture 2.3 on December 11. The proof of existence arrived December 20, after Kapre’s December 12 argument for both existence and optimality. TruReTuring’s earlier work concerns Conjecture 2.4, a different construction. [Literature review](<../../PRIORITY.md#three-sector-all-radii>) · [Original question](<https://arxiv.org/abs/2609.33718>) · [TruReTuring on 2.4](<https://github.com/the-omega-institute/trureturing/pull/11317>) · [Order bound · statement](<https://github.com/lean4human/L4H-20261211-030741-F750-ThreeQuartersCirculantOrderBoundForEvenSectorDiameter/pull/1>) · [Existence · statement](<https://github.com/lean4human/L4H-20261211-030739-4C12-PrescribedThreeQuarterCirculantsRealizeEveryEvenDiameter/pull/1>) · [Later existence proof](<https://github.com/lean4human/L4H-20261211-030739-4C12-PrescribedThreeQuarterCirculantsRealizeEveryEvenDiameter/pull/2>)

**Method and credit.** Source of the question or construction — Dalfó, Fiol and Reyes, Conjecture 2.3. Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [Sharp orders for three-quarters circulant digraphs](<../../solves/three-sector-circulants/>)

## Sources

- [Original question](<https://arxiv.org/abs/2609.33718>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/three-sector-circulants/paper.pdf>)
- [Lean proof and replay](<https://github.com/sarveshkapre/discoveries/tree/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/three-sector-circulants>)
- [Separate work on Conjecture 2.4](<https://github.com/the-omega-institute/trureturing/pull/11317>)
- [Hexagon preprint 2612.02286v1](<https://hexagonmath.org/2612.02286v1>)
