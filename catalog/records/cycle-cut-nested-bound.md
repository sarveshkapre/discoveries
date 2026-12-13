# A stronger lower bound for one-round cycle coloring

Extremal combinatorics · 2026-12-12 · Partial result

**Question.** How large can the expected fraction of bichromatic edges be when each vertex of an oriented cycle uses the same rule on three neighboring independent uniform seeds?

**Result.** A 24-bit rule cuts more than 0.75882437858541 of the edges in expectation, about 0.00000225538 above the construction of Flin et al. The unrestricted optimum 2λ₃ remains open.

**Verification.** Lean-checked lower bound. NestedCut.real_probability and NestedCut.compare_to_published compare the rule with 1 − 94835/393216. The formal model uses Borel rules and iterated integrals. Preprint v1 has no external review or claim of historical priority.

**Method and credit.** Thirteen nested layers extend the recursive cutoff of Flin, Raevskaya, Stimpert, Suomela and Yang. Opposite tie conventions allow exact integer counts. Sarvesh Kapre directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the preprint.

**In this archive.** [Nested cutoffs for one-round cycle coloring](<../../solves/nested-cycle-cuts/>)

## Sources

- [Preprint v1](<https://github.com/sarveshkapre/discoveries/blob/4a9357897dd69d2e9802489aa3e67d0f0a279989/solves/nested-cycle-cuts/paper.pdf>)
- [Lean proof package](<https://github.com/sarveshkapre/discoveries/tree/4a9357897dd69d2e9802489aa3e67d0f0a279989/solves/nested-cycle-cuts>)
- [Majer and Novaga, equations (1)–(2)](<https://arxiv.org/abs/2604.14671v2>)
- [Flin et al., 2-Coloring Cycles in One Round](<https://arxiv.org/abs/2603.04235v2>)
- [Earlier construction and formal comparison](<https://github.com/suomela/2-coloring-1-round/tree/aa04b54db9a48d7a5084e263c147607af7744498/Distributed2Coloring/UpperBound/Recursive3Param>)
