# A finite prefix criterion for Problem 6.3

Number theory · 2026-12-12 · Research result

**Question.** When does dₘ(pn) agree with dₘ(n) modulo pᴷ at every positive index?

**Result.** For an odd prime p, positive color parameter m and precision K ≥ 1, the congruence dₘ(pn) ≡ dₘ(n) modulo pᴷ holds for every positive n exactly when it holds through (p − 1)(K − 1). The test depends only on m modulo p to the power K − 1.

**Verification.** Lean-checked. Lean verifies the finite criterion and its application to the printed exponent. A separate written formula explains the numerical table in the original paper.

**Priority unresolved.** Zixuan He’s December 4 abstract announces a finite criterion for the same triples, with a different cutoff. Kapre supplies a uniform endpoint and a checked proof. The earlier manuscript was unavailable, so equivalence and priority remain unresolved. [Literature review](<../../PRIORITY.md#uz-c63-prefix>) · [Open problem text · §6](<https://arxiv.org/abs/1904.03398>) · [Original question](<https://doi.org/10.1007/s11139-020-00256-z>) · [He, Dec 4 · DataCite abstract](<https://api.datacite.org/dois/10.5281/zenodo.24803025>) · [Weisstein, MathWorld](<https://mathworld.wolfram.com/ColoredBase-PowerPartition.html>)

**Method and credit.** Source of the question or construction — Ulas and Żmija, Problem 6.3. Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [Classifying one-step congruences for colored partitions](<../../solves/colored-partitions-63/>)

## Sources

- [Original question](<https://doi.org/10.1007/s11139-020-00256-z>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/colored-partitions-63/paper.pdf>)
- [Lean proof and replay](<https://github.com/sarveshkapre/discoveries/tree/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/colored-partitions-63>)
- [Hexagon preprint](<https://hexagonmath.org/2612.02736v1>)
