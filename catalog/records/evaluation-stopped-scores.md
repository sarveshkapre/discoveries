# What a stopped score reveals

Probability · 2026-12-15 · Stopped testing

**Question.** Can a decision and a stopping time identify the population distribution of all potential scores?

**Result.** Yes under exchangeability. At a 17-of-20 threshold, the sharp inverse variation factor is 120093060/1001. One explicit pair of disjoint score laws requires exactly 83,159 independent records for optimal accuracy of 75% with equal priors.

**Verification.** Proof and computation. The record count applies to this pair. A separate complete-run audit on 1% of cases brings the worst amplification below 100.

**Method and credit.** Prékopa studied bounds from binomial moments. Pătrașcu and Thorup studied structured random maps. DeVeaux, Kane and Zelterman describe the stopping rule, and Ipsen and Selee study the matrix norm used in the inverse bound. Fluri and coauthors motivated the 17-of-20 example. NIST provides the polynomial parameters. All data here are synthetic. Sarvesh Kapre directed the research. OpenAI Codex developed the arguments, strengthened the bounds, wrote the formal checks and programs, and drafted the paper.

**In this archive.** [Rare labels, stopped scores and signs in polynomial products](<../../solves/benchmark-measurements/>)

## Sources

- [Stopped negative binomial sampling](<https://arxiv.org/abs/1508.01264>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/5511150f00c65b0be6b16b5246c0b298e01857f8/solves/benchmark-measurements/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/f24213c0814357a876d8c043d41b7d0192558e15/solves/benchmark-measurements>)
- [Prékopa on probability bounds](<https://doi.org/10.1287/opre.38.2.227>)
- [Pătrașcu and Thorup](<https://arxiv.org/abs/1011.5200>)
- [Ipsen and Selee](<https://doi.org/10.1137/090752948>)
- [Fluri and coauthors](<https://arxiv.org/abs/2607.18538>)
- [FIPS 203](<https://doi.org/10.6028/NIST.FIPS.203>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25649690>)
