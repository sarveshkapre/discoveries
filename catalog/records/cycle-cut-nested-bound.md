# A stronger lower bound for one-round cycle coloring

Extremal combinatorics · 2026-12-12 · Partial result

**Question.** How large can the expected fraction of bichromatic edges be when each vertex of an oriented cycle uses the same rule on three neighboring independent uniform seeds?

**Result.** A rule using 24 bits per vertex cuts more than 0.758841614915536 of the edges in expectation, about 0.0000194917 above the construction of Flin et al. Moschovakos later determined the optimum over measurable rules.

**Verification.** Lean-checked lower bound. NestedCut.Unequal.flipped_probability and flipped_bound verify the improved bound for Borel rules with iterated integrals. This strengthens the centered construction in v1. Preprint v2 has no external review or claim of historical priority.

**Related literature.** Flin and coauthors gave bounds. Kapre’s December 13 proof optimizes the nested family. Moschovakos’s December 16 Theorem 1 gives the complementary error rate for all measurable rules and attains it there. Its global upper bound belongs to that later paper. [Literature review](<../../PRIORITY.md#cycle-cut-unequal-supremum>) · [Original question](<https://arxiv.org/pdf/2604.14671v2#page=3>) · [Flin and coauthors](<https://arxiv.org/abs/2603.04235v2>) · [Earlier construction](<https://github.com/sarveshkapre/discoveries/blob/main/solves/nested-cycle-cuts/README.md>) · [Moschovakos · Theorem 1](<https://arxiv.org/abs/2612.26328>)

**Method and credit.** Unequal outer intervals and color inversion extend the recursive cutoff of Flin, Raevskaya, Stimpert, Suomela and Yang. A weighted count accounts for the bias of the inner rule. Sarvesh Kapre directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the preprint.

**In this archive.** [Nested cutoffs for one-round cycle coloring](<../../solves/nested-cycle-cuts/>)

## Sources

- [Original question](<https://arxiv.org/abs/2603.04235v2>)
- [Preprint v2](<https://github.com/sarveshkapre/discoveries/blob/782cc696fd540a3193335755c70438e5bc74dbb6/solves/nested-cycle-cuts/paper.pdf>)
- [Lean proof package](<https://github.com/sarveshkapre/discoveries/tree/782cc696fd540a3193335755c70438e5bc74dbb6/solves/nested-cycle-cuts>)
- [Majer and Novaga, equations (1)–(2)](<https://arxiv.org/abs/2604.14671v2>)
- [Earlier construction and formal comparison](<https://github.com/suomela/2-coloring-1-round/tree/aa04b54db9a48d7a5084e263c147607af7744498/Distributed2Coloring/UpperBound/Recursive3Param>)
- [Earlier preprint v1](<https://github.com/sarveshkapre/discoveries/blob/4a9357897dd69d2e9802489aa3e67d0f0a279989/solves/nested-cycle-cuts/paper.pdf>)
- [Hexagon preprint](<https://hexagonmath.org/2612.02739v1>)
- [Palomar](<https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000169&version=1>)
- [Moschovakos · Theorem 1](<https://arxiv.org/abs/2612.26328>)
