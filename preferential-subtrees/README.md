# A uniform polynomial gap for preferential attachment subtrees

Grow a tree from one edge by choosing a uniformly random half-edge at each step and attaching a leaf at its incident vertex. There are constants ε and C greater than zero such that for each prescribed tree on n ≥ 2 vertices the probability of a common subtree of size at least n^(1−ε) is at most C n^(−ε).

The planted recursion assigns one slot for the incoming edge and one for each child, with multiplicity. Splitting at the original edge gives the two planted halves. A connected match has a highest vertex on the growing side. On the prescribed side every root is tried, and child branches may be skipped or matched injectively in any order. Section 9 explains the graph interpretation. The comparison covers the recursive model for ordinary degree attachment. Affine extensions and the almost sure growth exponent have written proofs.

[Paper](https://github.com/sarveshkapre/discoveries/blob/800880184b269522aee20c6f6b35a0f630450f92/solves/preferential-subtrees/paper.pdf) · [Original proof and checks](https://github.com/sarveshkapre/discoveries/tree/800880184b269522aee20c6f6b35a0f630450f92/solves/preferential-subtrees) · [Bäumler et al., Section 1.3](https://arxiv.org/abs/2609.30098v1)

The challenge contains statement placeholders. The solution imports the proofs and prints their axiom dependencies. Run lake build in this directory with the pinned toolchain.

OpenAI Codex developed the arguments, wrote the formalizations and checks, drafted the text and prepared this module port. Sarvesh Kapre directed the research and approved the paper and proof release.
