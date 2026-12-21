# Separated minor increments for growing boxes

Combinatorics · 2026-12-15 · Combinatorics

**Question.** For which pairs of indices is the log-concavity minor nondecreasing as the box grows?

**Result.** For any d ≥ 2 and arbitrary positive offsets, every pair with j ≥ (d−1)i has this property. The first diagonal increment also holds in all dimensions.

**Verification.** Partial result. The rank lemma covers ranks up to the longest side on the lower half. A compressed rectangle can fail outside that range.

**Method and credit.** Kurşungöz posed the unimodality question. Cinna Davis gives a proposed general proof of unimodality. These coefficient inequalities strengthen the conclusion for specific families. General profile log-concavity and the middle ranks of arbitrary weighted boxes remain unresolved here. Sarvesh Kapre is the author. OpenAI Codex contributed to the arguments, explored examples and generated code, Lean proofs and manuscript text.

**In this archive.** [Log-concavity for component profiles and minor inequalities for growing boxes](<../../solves/kursungoz-profiles/>)

## Sources

- [Kurşungöz’s recurrence](<https://arxiv.org/html/2502.17117v1>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/218a0dadecfa632f64207ce47887c8ba00f79a8e/solves/kursungoz-profiles/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/67e6bd752101c4eff4e7bdc9cea71a8496726588/solves/kursungoz-profiles>)
- [Davis’s proposed unimodality proof](<https://itsdavis.com/solved-conjectures/results/kursungoz-generalized-q-bessel/>)
- [Gessel’s q-exponential formula](<https://doi.org/10.1016/0012-365X(82)90189-3>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268778>)
