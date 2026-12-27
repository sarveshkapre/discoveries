# A Wolstenholme-prime obstruction to Conjecture 6.2

Number theory · 2026-12-12 · Counterexample

**Question.** Does νₚ(d₁(p²n) − d₁(n)) always equal 3 + νₚ(n) for primes p ≥ 5?

**Result.** For p = 16843 and n = 1, the difference is divisible by p⁴. For every prime p ≥ 5 the written proof computes the difference modulo p⁴ as n times (binom(2p − 1,p − 1) − 1).

**Verification.** Lean-checked. Lean verifies the counterexample. The paper gives the leading residue for every prime p ≥ 5 in the one-color parameter case.

**Priority unresolved.** Zixuan He’s December 4 abstract says the leading residue vanishes at Wolstenholme primes. This implies the obstruction at 16,843. The earlier proof was unavailable. Kapre’s example has a Lean certificate. [Literature review](<../../PRIORITY.md#uz-c62-wolstenholme>) · [Open problem text · §6](<https://arxiv.org/abs/1904.03398>) · [Original question](<https://doi.org/10.1007/s11139-020-00256-z>) · [He, Dec 4 · DataCite abstract](<https://api.datacite.org/dois/10.5281/zenodo.24803025>) · [McIntosh on Wolstenholme primes](<https://doi.org/10.4064/aa-71-4-381-389>) · [Weisstein, MathWorld](<https://mathworld.wolfram.com/ColoredBase-PowerPartition.html>)

**Method and credit.** Source of the question or construction — Ulas and Żmija, Conjecture 6.2. Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [A Wolstenholme-prime obstruction to a colored partition valuation conjecture](<../../solves/colored-partitions-62/>)

## Sources

- [Original question](<https://doi.org/10.1007/s11139-020-00256-z>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/colored-partitions-62/paper.pdf>)
- [Lean proof and replay](<https://github.com/sarveshkapre/discoveries/tree/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/colored-partitions-62>)
- [McIntosh on Wolstenholme primes](<https://doi.org/10.4064/aa-71-4-381-389>)
- [Hexagon preprint 2612.02706v1](<https://hexagonmath.org/2612.02706v1>)
