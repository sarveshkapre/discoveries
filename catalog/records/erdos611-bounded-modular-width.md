# A sharp packing power for graph substitution

Combinatorics · 2026-12-15 · Graph transversals

**Question.** If each maximal independent set has at least cN vertices, how many points suffice to meet them all at width r?

**Result.** At most c raised to −1/log₂(r/(r−1)), regardless of depth. The underlying packing exponent is sharp for arbitrary r-item weights. The exponent on i in τiᵖ ≤ N is asymptotically optimal for graphs.

**Verification.** Lean and proof. This treats bounded modular width. The optimal two graph exponents can exceed the general packing exponent.

**Method and credit.** Cinna Davis gives a small-weight packing lemma and earlier bounds for bounded modular width. The proof here sharpens the packing exponent and uses the partition condition in both directions. Davis’s separate unrestricted result and the work of Cooper and Hollars give context for the graph question. Sarvesh Kapre is the author. OpenAI ChatGPT assisted the original study. OpenAI Codex developed the sharp packing argument, the graph constructions and the enlarged census, formalized the proofs and drafted the paper.

**In this archive.** [Sharp power rounding and transversals in graphs of bounded modular width](<../../solves/erdos611-modular-width/>)

## Sources

- [Erdős problem 611](<https://www.erdosproblems.com/611>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/b70f669a93d3e130b5e4592bcbc7e3aecdff7bfa/solves/erdos611-modular-width/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/8bfe58d0686a1b75b893f904f10e0abe272de29b/solves/erdos611-modular-width>)
- [Davis on bounded width](<https://itsdavis.com/solved-conjectures/docs/bollobas-erdos-tuza-research/>)
- [Davis on unrestricted graphs](<https://itsdavis.com/solved-conjectures/results/erdos-611-clique-transversals/linear-transversals/>)
- [Cooper and Hollars](<https://arxiv.org/abs/2607.15486>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25649731>)
