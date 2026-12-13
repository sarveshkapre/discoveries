# The exact supremum for nested cycle cutoffs

Extremal combinatorics · 2026-12-12 · Research result

**Question.** Among the finite centered substitutions in Section 3 of the preprint, how large can the cut probability be?

**Result.** The supremum is (37 − 9ρ²)/48, where ρ is the positive root of 3ρ³ + 3ρ² + 3ρ = 1. A 24-bit rule falls short by less than 3.6 × 10⁻¹⁶. The upper bound applies only to this family.

**Verification.** Lean-checked family optimum. NestedCut.algebraic_bound and NestedCut.bits24_gap concern the same preprint as the lower bound on 2λ₃. Preprint v1 has no external review or claim of historical priority.

**Method and credit.** A polynomial identity bounds each layer. Integer scaling and a limit give the reverse inequality for the supremum. Sarvesh Kapre directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the preprint.

**In this archive.** [Nested cutoffs for one-round cycle coloring](<../../solves/nested-cycle-cuts/>)

## Sources

- [Preprint v1](<https://github.com/sarveshkapre/discoveries/blob/4a9357897dd69d2e9802489aa3e67d0f0a279989/solves/nested-cycle-cuts/paper.pdf>)
- [Lean proof package](<https://github.com/sarveshkapre/discoveries/tree/4a9357897dd69d2e9802489aa3e67d0f0a279989/solves/nested-cycle-cuts>)
- [Majer and Novaga, equations (1)–(2)](<https://arxiv.org/abs/2604.14671v2>)
- [Flin et al., 2-Coloring Cycles in One Round](<https://arxiv.org/abs/2603.04235v2>)
- [Earlier construction and formal comparison](<https://github.com/suomela/2-coloring-1-round/tree/aa04b54db9a48d7a5084e263c147607af7744498/Distributed2Coloring/UpperBound/Recursive3Param>)
