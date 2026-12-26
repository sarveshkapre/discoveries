# Integer-line fitting modulo a prime

Discrete mathematics · 2026-11-29 · Proof submission

**Question.** Does reducing points modulo a random prime preserve their distance from integer lines?

**Result.** Two points give agreement 1/2 for the best signed integer line and 1 modulo every odd prime. The worst gap for nonnegative coefficients is 1 − 1/(n+1) when all primes exceed n. Rational and modular optima agree for every prime p > n², including nonnegative weighted data.

**Verification.** Lean-verified; community submission open. The counterexample addresses the positive-gap formulation in AICR 0074. The printed Definition 5.36 subtracts in the other direction. The community submission remains open.

**Method and credit.** Sarvesh Kapre directed the study. OpenAI Codex developed the arguments, independent computations and Lean proofs. The community submission is open.

**In this archive.** [Integer and rational lines under reduction modulo a prime](<../../solves/line-fitting-mod-prime/>)

## Sources

- [Original question](<https://aicr.info/c/0074/>)
- [GitHub submission](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/267>)
- [Source paper](<https://eprint.iacr.org/2025/1722>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/c44bfa2a21c972ae9fae21854aed82b8cbd4687d/c/0074/pdf/proof.pdf>)
- [Lean proofs and paper](<https://github.com/sarveshkapre/discoveries/tree/main/solves/line-fitting-mod-prime>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25657439>)
