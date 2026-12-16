# Shortest modular flow steps without a direct integer lift

Graph theory · 2026-12-15 · Graph flows

**Question.** How short can a modular cycle move be if it has no pair of adjacent integer lifts?

**Result.** For 3 ≤ c ≤ k − 3 the minimum is 2⌈k/(c − 2)⌉ + 2⌈k/(k − c − 2)⌉. Simple planar cubic graphs attain the bound with an induced cycle. The paper gives a sharp extension when cuts must retain extra edges.

**Verification.** Proof and computation. The original lower bound is Goel’s. The cut certificates and the extension address direct adjacency. A path through intermediate flows may exist.

**Method and credit.** Dave Goel proved the ordinary lower bound, the lifting criterion and the direct lifts for increments of magnitude one and two. The examples attain that bound. The paper also accounts for two connectivity requirements. Sarvesh Kapre is the author. OpenAI Codex developed the connectivity refinement and cubic construction and assisted with the original examples, formalization, programs, proof and manuscript.

**In this archive.** [Sharp length thresholds for lifting modular flow steps](<../../solves/flow-direct-lift-threshold/>)

## Sources

- [Goel’s lower bound, inequality (5)](<https://hexagonmath.org/pdf/2611.00521v1#page=9>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/bd350501f3406a7ffae4c973a38d744ac1211870/solves/flow-direct-lift-threshold/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/2cd6b0deedbf6feb90803b14f62f8ab0ca7b8957/solves/flow-direct-lift-threshold>)
- [Esperet et al., Problem 2.6](<https://arxiv.org/pdf/2512.17342v4#page=6>)
- [Goel’s cut criterion and bound](<https://hexagonmath.org/2611.00521v1>)
- [Goel’s uniform connectivity results](<https://hexagonmath.org/2611.01084v2>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268666>)
