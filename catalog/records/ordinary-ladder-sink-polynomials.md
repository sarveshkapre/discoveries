# Sink polynomials for equal-size clique paths

Combinatorics · 2026-12-15 · Closed form

**Question.** What happens for two vertices in every column and complete joins between columns?

**Result.** The coefficient of t^(j+1) is 2ⁿ3ⁿ⁻¹ times binom(n,2j+1). The normalized law agrees with that on the ordinary path.

**Verification.** Written proof and direct enumeration. Counting switches in the sequence of interleaving endpoints gives the formula. The ordinary two-rail ladder has a different law.

**Method and credit.** The inverse construction uses Wendroff’s interlacing argument and builds on the sink-polynomial literature of Alexandersson and Saud Maia Leite. The ladder application uses Hikita’s positivity theorem. PrimordialAA has a separate Lean submission for A321982. Sarvesh Kapre directed the study. OpenAI Codex developed the inverse construction, wrote the programs and Lean proofs, and drafted the manuscript.

**In this archive.** [Realizing sink distributions by paths of cliques](<../../solves/ordinary-ladder-positivity/>)

## Sources

- [Original question](<https://oeis.org/A321982>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/8c77640e6303b119649dea99e224f82d8cf22f7b/solves/ordinary-ladder-positivity/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/fd03fd4f158c8385f4acf09ffa57b96dbd5d848c/solves/ordinary-ladder-positivity>)
- [Sink polynomials](<https://arxiv.org/abs/2610.41502>)
- [Wendroff on orthogonal polynomials](<https://doi.org/10.1090/S0002-9939-1961-0131120-2>)
- [Hikita’s theorem](<https://arxiv.org/abs/2410.12758v2>)
- [Earlier ladder submission](<https://lefttosolve.com/p/oeis-a321982>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268784>)
