# Locating the mass cutoff for the root lattice

Geometry of numbers · 2026-12-15 · Asymptotic expansion

**Question.** At what z does the sum of (z/N) raised to the squared norm over zero-sum integer vectors of length N reach 3/2?

**Result.** The cutoff has a convergent series in 1/N near zero. Its first terms are approximately 0.6688795767 + 0.4740259677/N + 0.2859420499/N².

**Verification.** Series proof and finite checks. The paper gives the exact expressions and the determinant-one conversion. Half-weight cycles have squared covolume N/2^(N−1) and fail weak stability from rank two.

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
