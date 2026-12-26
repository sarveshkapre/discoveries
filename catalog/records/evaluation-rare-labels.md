# When does a random map hit a mark?

Probability · 2026-12-15 · Random maps

**Question.** What chance of a hit is guaranteed if any two inputs land independently and any three marks are independent?

**Result.** For independent stages at load λ between one and two the limiting minimum is λ times the smaller of (11 − 2λ)/24 and (80 − 17λ)/162. We give a finite error of order 1/√M and characterize the limiting occupancy fractions.

**Verification.** Proof and Lean estimates. The theorem covers all growing integer sizes. The Lean checks include the weighted covariance estimate and the scalar margins. The probability argument is written.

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
