# A composite-base case of Conjecture 6.8

Number theory · 2026-12-12 · Partial result

**Question.** For composite bases with two distinct prime divisors, are the valuations unbounded and nonregular?

**Result.** Count partitions into powers of six, using six colors for unit parts and five for every other allowed size. The largest exponent r for which 6ʳ divides the count is unbounded. Its sequence is also not 6-regular.

**Verification.** Lean-checked. Lean verifies both conclusions at base six and parameter one. The argument leaves the other composite bases and color parameters open.

**No earlier match for this finding.** The question concerns every non-prime-power base and positive parameter. The argument supplies both conclusions for one pair. The prime-base results do not cover it. MathWorld credits this special case. [Literature review](<../../PRIORITY.md#uz-c68-six>) · [Open problem text · §6](<https://arxiv.org/abs/1904.03398>) · [Original question](<https://doi.org/10.1007/s11139-020-00256-z>) · [Weisstein, MathWorld](<https://mathworld.wolfram.com/ColoredBase-PowerPartition.html>) · [Prime-base results](<https://arxiv.org/abs/1809.04628>) · [AI Proof Watch · scope](<https://aiproofwatch.com/updates/unbounded-valuations-and-nonregularity-for-a-colored-senary-partition--b251f01d>)

**Method and credit.** Source of the question or construction — Ulas and Żmija, Conjecture 6.8, base six and parameter one. Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [Unbounded valuations and nonregularity for a colored senary partition sequence](<../../solves/colored-partitions-68/>)

## Sources

- [Original question](<https://doi.org/10.1007/s11139-020-00256-z>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/colored-partitions-68/paper.pdf>)
- [Lean proof and replay](<https://github.com/sarveshkapre/discoveries/tree/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/colored-partitions-68>)
- [Hexagon preprint](<https://hexagonmath.org/2612.02745v1>)
