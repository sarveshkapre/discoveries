# Exact certificates for cross-block divisibility

Number theory · 2026-12-15 · Interval LCMs

**Question.** How large would the common divisors have to be for a collision at five or six?

**Result.** The auxiliary polynomials and bounded search force each cross-block gcd above 10⁷² at five and 10²⁸ at six. The LCM would need 25 or 36 distinct prime factors, respectively.

**Verification.** Finite verification. All 319 auxiliary polynomials were regenerated and 9,240 vanishing conditions were checked. These are hypothetical constraints.

**Method and credit.** Danesh and Bianchetti developed the prime-power transport method. Wu studied special witnesses, including doubled pairs. Solitude1312 supplied a Farey method used in an earlier bounded check. Julsgaard reports complete arguments at five and six and credits earlier work by MaxwellLaw and k4its1t. Wang reports larger bounded searches. The bounded checks here are included for reproducibility. Sarvesh Kapre is the author. OpenAI ChatGPT assisted the earlier work. OpenAI Codex developed the strengthened separation argument, wrote the Lean modules and new searches, adapted the certificate checks and drafted the paper.

**In this archive.** [Separation and prime powers in disjoint blocks with equal least common multiples](<../../solves/consecutive-interval-lcms/>)

## Sources

- [Erdős problem 677](<https://www.erdosproblems.com/677>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/71b08276c6c0fc762212f20706c65e92bbd787c2/solves/consecutive-interval-lcms/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/1202c9a89464ea0ac358c9cff6cd02ddbecec596/solves/consecutive-interval-lcms>)
- [Danesh and Bianchetti](<https://doi.org/10.14445/22315373/IJMTT-V72I9P101>)
- [Dickson Wu](<https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-29-000011>)
- [Solitude1312](<https://github.com/Solitude1312/open-math-agents/blob/14746001da4bb7e1cb0ea836cab14216a8872676/research/erdos-2026-12-02/677/LCMApproximants.md>)
- [Thomas Julsgaard](<https://aixiv.online/abs/2612.03214>)
- [Ethan Cheung Wang](<https://isitsolved.com/journal/2612.01470/erdos-677-theorem-g-exclusions-to-2176-000-000-k-7-and-220>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25649700>)
