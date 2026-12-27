# Sharpness in the colored binary partition dilation conjecture

Number theory · 2026-12-12 · Replication

**Question.** Does the last lower bound in Conjecture 6.1 attain equality for each odd color count in its second class?

**Result.** Consider partitions into powers of two with 2m colors for unit parts and m colors for larger parts. At m = 15 the difference between the counts at 4n and n is divisible by 2 raised to 7 + ν₂(n) for every positive n. This refutes the proposed sharpness in Conjecture 6.1.

**Verification.** Lean-checked. The formal proof covers m = 15. The written proof extends the strict bound to every positive m congruent to 15 modulo 16 and treats the other parity classes.

**Earlier solution.** An AI-assisted MathDB draft dated November 3 and archived November 19 proves the bounds and excludes equality for the entire class m ≡ 15 modulo 16, with the unit colors counted twice. Kapre’s December 12 work includes a Lean check for m = 15. [Literature review](<../../PRIORITY.md#uz-c61-sharpness>) · [Open problem text · §6](<https://arxiv.org/abs/1904.03398>) · [Original question](<https://doi.org/10.1007/s11139-020-00256-z>) · [MathDB 342364 · §2](<https://github.com/mjkang-estrella/math/blob/f72625fd84a4ba5b9128724f356bff20d008f295/openai-proof-research/frontier/campaigns/2026-10-27/new-discoveries-batch2/new-twenty-2026-10-31/mathdb-submissions/342364-valuation-differences-for-coloured-binary-partitions-the-ful/paper.pdf>) · [Formal statements](<https://github.com/mjkang-estrella/math/blob/f72625fd84a4ba5b9128724f356bff20d008f295/openai-proof-research/frontier/campaigns/2026-10-27/new-discoveries-batch2/new-twenty-2026-10-31/mathdb-submissions/342364-valuation-differences-for-coloured-binary-partitions-the-ful/SUBMISSION.md>) · [He · abstract](<https://api.datacite.org/dois/10.5281/zenodo.24803025>)

**Method and credit.** Source of the question or construction — Ulas and Żmija, Conjecture 6.1. Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [Dilation congruences for colored binary partitions with extra unit colors](<../../solves/colored-partitions-61/>)

## Sources

- [Original question](<https://doi.org/10.1007/s11139-020-00256-z>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/colored-partitions-61/paper.pdf>)
- [Lean proof and replay](<https://github.com/sarveshkapre/discoveries/tree/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/colored-partitions-61>)
- [Hexagon preprint](<https://hexagonmath.org/2612.02731v1>)
