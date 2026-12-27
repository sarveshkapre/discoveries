# The exact limit of nested cycle cutoffs

Graph theory · 2026-12-13 · Restricted optimum

**Question.** How well can the nested construction do when widths and inversions vary?

**Result.** The supremum P over finite nested rules satisfies 0.75884161491553714523 < P < 0.75884161491553714524. It is irrational and is never attained by a finite uniform rule. This gives a lower bound on 2λ₃.

**Verification.** Lean 4.33.1 · formal proof. The archived replay covers all 23 modules under Lean 4.33.1. The recorded axiom reports use only standard Lean axioms. No claim of peer review is made.

**No earlier match for this finding.** Flin and coauthors gave bounds. Kapre’s December 13 proof optimizes the nested family. Moschovakos’s December 16 Theorem 1 gives the complementary error rate for all measurable rules and attains it there. Its global upper bound belongs to that later paper. [Literature review](<../../PRIORITY.md#cycle-cut-unequal-supremum>) · [Original question](<https://arxiv.org/pdf/2604.14671v2#page=3>) · [Flin and coauthors](<https://arxiv.org/abs/2603.04235v2>) · [Earlier construction](<https://github.com/sarveshkapre/discoveries/blob/main/solves/nested-cycle-cuts/README.md>) · [Moschovakos · Theorem 1](<https://arxiv.org/abs/2612.26328>)

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex assisted with the mathematical arguments, Lean code and verification.

**In this archive.** [The exact limit of nested cutoffs for one-round cycle coloring](<../../solves/nested-cutoff-limit/>)

## Sources

- [Lean proof and scope](<https://github.com/sarveshkapre/discoveries/blob/main/solves/nested-cutoff-limit/README.md>)
- [Original question](<https://arxiv.org/pdf/2604.14671v2#page=3>)
- [Earlier bounds of Flin et al.](<https://arxiv.org/abs/2603.04235v2>)
- [Earlier construction](<https://github.com/sarveshkapre/discoveries/blob/main/solves/nested-cycle-cuts/README.md>)
