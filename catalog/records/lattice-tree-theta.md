# A tree-packing bound for Gaussian mass

Geometry of numbers · 2026-12-15 · Classical consequence

**Question.** How does the mass of root-pinned integer potentials depend on the packing of spanning trees?

**Result.** For N = n+1 vertices, nonnegative weights of connected support and packing mass τ, the mass at t is at most θ(tτ) raised to n. Taking tτ ≥ log(6n) suffices for mass at most 3/2.

**Verification.** Written proof and Lean endpoint. The packing theorem is classical. The argument uses a tree average, and a cut bound translates it to lattices with an obtuse superbase.

**Method and credit.** Bost and Chen proved stability of the root lattice. Letwin, Reis and Rothvoss give the general reverse Minkowski scale. The graph bound uses classical fractional packing and convexity. Sarvesh Kapre directed the study. OpenAI Codex developed arguments, wrote code, ran the checks and drafted the preprint.

**In this archive.** [A Gaussian mass cutoff for the root lattice](<../../solves/tree-packing-theta/>)

## Sources

- [Letwin, Reis and Rothvoss, Theorem 1.7](<https://arxiv.org/abs/2610.29238>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/bea1cf91e67622f34777040faa08fd8c9f56924d/solves/tree-packing-theta/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/e12cd51799fdab278e7a54be2d6c4e9b6405c0db/solves/tree-packing-theta>)
- [Bost and Chen, Proposition 1.11](<https://arxiv.org/abs/1203.0216>)
- [Chekuri, Quanrud and Xu, Theorem 2.1](<https://chekuri.cs.illinois.edu/papers/kcut-revisited-sidma.pdf>)
- [Wainwright, Jaakkola and Willsky on tree reweighting](<https://people.csail.mit.edu/tommi/papers/WaiJaaWil05_Upper.pdf>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269269>)
