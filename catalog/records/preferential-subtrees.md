# Common subtrees of preferential attachment trees

Probability and combinatorics · 2026-12-26 · Research result

**Question.** Can preferential attachment trees share a common subtree of nearly linear size?

**Result.** With high probability the largest match loses a fixed power of the tree size. The bound holds uniformly against any prescribed tree of the same order.

**Verification.** Ordinary preferential attachment bound checked in Lean, with written proofs of the extensions and exponent formula. Author preprint. A proposed negative answer to the ordinary preferential attachment question of Bäumler et al., §1.3, third bullet. PA.polynomial_gap in PAMain.lean proves Theorem 1 for degree attachment against any fixed comparison tree of the same order. The planted tree and edge laws are finite recursions. PAGraph.lean specifies the unrooted matching model. See the final section for the correspondence with ordinary graphs. The remaining cases of Theorem 1 and all of Theorem 2 have written proofs only. The earlier disproof for uniform attachment and the canonical matching and Galton–Watson precedents are credited in the paper.

**Method and credit.** Sarvesh Kapre directed the investigation and approved the preprint. OpenAI Codex developed the arguments, wrote the Lean proofs and checks, and drafted the paper under the author’s direction.

**In this archive.** [Common subtrees of preferential attachment trees](<../../solves/preferential-subtrees/>)

## Sources

- [Bäumler et al., Section 1.3](<https://arxiv.org/abs/2609.30098v1>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/preferential-subtrees/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/preferential-subtrees>)
- [Paper and references](<https://sarveshkapre.com/papers/preferential-subtrees/>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.common-subtrees-preferential-attachment>)
