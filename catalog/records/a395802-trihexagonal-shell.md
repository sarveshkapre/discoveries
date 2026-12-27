# Exley’s 23-cell trihexagonal boundary

Discrete geometry · 2026-11-28 · Replication

**Question.** Can a connected 23-tile shell on the trihexagonal tiling enclose at most 29 tiles?

**Result.** A 23-tile shell encloses 31, as Triviality had shown. Yiran Xu later proved that 31 is optimal. The family with 12r + 11 tiles around 9r² + 15r + 7 for r ≥ 1 agrees with yiliya6’s earlier construction and rules out the proposed asymptotic constant.

**Verification.** Lean checks the size-23 witness and its infinite exterior. The radius family and the asymptotic bound have written proofs..

**Earlier solution.** Triviality exhibited 23 around 31 on September 20. Kapre’s November 28 record documents a Lean check of this size. On November 29, yiliya6 gave the family 12k − 1 around 9k² − 3k + 1. Setting k = r + 1 gives the December 5 paper’s family. Yiran Xu’s later minimum formula proves 31 optimal. [Literature review](<../../PRIORITY.md#a395802-trihexagonal-shell>) · [OEIS A395802](<https://oeis.org/A395802>) · [Triviality · September 20](<https://github.com/sharonbasovich/norththehackers/blob/5d1ab5953561468ede0175476ed2f0c98ed80995/apps/web/lib/published-proofs.ts>) · [yiliya6 · November 29](<https://github.com/sharonbasovich/norththehackers/pull/13>) · [He · December abstract](<https://api.datacite.org/dois/10.5281/zenodo.24767312>) · [Xu · full formula](<https://github.com/rangergGod/a395802-trihexagonal-shells/blob/1938b5928a820dfeaab2672ba21ae86d3eebb029/paper/proof-en.tex>) · [Xu · minimum_all](<https://github.com/rangergGod/a395802-trihexagonal-shells/blob/1938b5928a820dfeaab2672ba21ae86d3eebb029/Trihex/Minimum.lean>)

**Recorded outcome.** Disproved.

**Method and credit.** OpenAI Codex assisted with the construction, formalization, computations and manuscript.

**In this archive.** [A 23-tile shell enclosing 31 tiles](<../../solves/trihexagonal-shell/>)

## Sources

- [Original conjecture](<https://oeis.org/A395802>)
- [Illustrated result](<https://sarveshkapre.com/blogs/trihexagonal-shell/>)
- [Lean proof](<https://sarveshkapre.com/research/trihexagonal-shell/Shell.lean>)
