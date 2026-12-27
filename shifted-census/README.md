# Reconstruction of a shifted Young diagram from extension counts

For a strict partition, the number of ways to add k boxes for every k determines the partition without its size. A second theorem recovers it from the unlabelled tree of extensions through depth 5m if all its parts are at most m.

A word stores the row lengths minus one in increasing order. A child adds a new shortest row or increments one row while keeping the lengths distinct. The list of paths retains repeated endpoints. Earlier rigidity results used the whole tree. Here the scalar counts suffice at all ranks, and the finite-depth theorem uses the tree itself. Neither theorem distinguishes two fillings of one shape.

[Paper](https://github.com/sarveshkapre/discoveries/blob/800880184b269522aee20c6f6b35a0f630450f92/solves/shifted-census/paper.pdf) · [Original proof and checks](https://github.com/sarveshkapre/discoveries/tree/800880184b269522aee20c6f6b35a0f630450f92/solves/shifted-census) · [Worley, Problem 2](https://arxiv.org/abs/2509.25446v3)

The challenge contains statement placeholders. The solution imports the proofs and prints their axiom dependencies. Run lake build in this directory with the pinned toolchain.

OpenAI Codex developed the arguments, wrote the formalizations and checks, drafted the text and prepared this module port. Sarvesh Kapre directed the research and approved the paper and proof release.
