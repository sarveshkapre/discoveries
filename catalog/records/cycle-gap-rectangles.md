# A strict gap for one-round cycle cuts

Graph theory · 2026-12-13 · Partial theorem

**Question.** What fraction of edges can a binary rule on three consecutive independent uniform seeds cut?

**Result.** For one-round Borel rules on three consecutive independent seeds, the optimal cut fraction satisfies 2λ₃ < 0.761202830149, below (5 + 4√2)/14. Moschovakos later determined the optimum over measurable rules.

**Verification.** Lean 4.33.1 · formal proof. The archived replay covers all 44 modules under Lean 4.33.1. The recorded axiom reports use only standard Lean axioms. No claim of peer review is made.

**Related literature.** Flin and coauthors gave bounds. Kapre’s December 13 proof optimizes the nested family. Moschovakos’s December 16 Theorem 1 gives the complementary error rate for all measurable rules and attains it there. Its global upper bound belongs to that later paper. [Literature review](<../../PRIORITY.md#cycle-cut-unequal-supremum>) · [Original question](<https://arxiv.org/pdf/2604.14671v2#page=3>) · [Flin and coauthors](<https://arxiv.org/abs/2603.04235v2>) · [Earlier construction](<https://github.com/sarveshkapre/discoveries/blob/main/solves/nested-cycle-cuts/README.md>) · [Moschovakos · Theorem 1](<https://arxiv.org/abs/2612.26328>)

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex assisted with the mathematical arguments, Lean code and verification.

**In this archive.** [What local optimality implies for one-round cycle coloring](<../../solves/cycle-variation/>)

## Sources

- [Lean proof and scope](<https://github.com/sarveshkapre/discoveries/blob/main/solves/cycle-variation/README.md>)
- [Original question](<https://arxiv.org/pdf/2604.14671v2#page=3>)
- [Earlier bounds of Flin et al.](<https://arxiv.org/abs/2603.04235v2>)
- [Moschovakos · Theorem 1](<https://arxiv.org/abs/2612.26328>)
