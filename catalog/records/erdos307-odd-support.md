# The all-odd reciprocal-product certificate

Number theory · 2026-12-15 · Formal verification

**Question.** How many distinct odd primes would a solution need?

**Result.** At least 1,414. With 1,412 primes the mass bound forces 1,174. Combining 326 quadratic-residue equations at forced primes gives a contradiction. Parity excludes 1,413.

**Verification.** Lean and exact certificate. The all-odd Lean theorem includes eight native-decision axioms. The separate Python script checks the row list and derives a contradiction by elimination.

**Method and credit.** Barbeau posed the problem. Israel and Rosen gave the disjointness and mass observations. Seva discussed two-cycles, Bado studied congruences, and Bonfioli excluded 59 primes and formalized that bound. Sarvesh Kapre directed the study. OpenAI Codex contributed derivations, proofs, programs, checks and the draft preprint.

**In this archive.** [Two restrictions on products of prime reciprocal sums](<../../solves/erdos307-reciprocal-primes/>)

## Sources

- [Erdős problem 307](<https://www.erdosproblems.com/307>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/55a7ee701fd75f96a1e8b3407a92a81d30926fa6/solves/erdos307-reciprocal-primes/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/e03411be15f5652b0f4019d95c9c7cb767920327/solves/erdos307-reciprocal-primes>)
- [Vico Bonfioli’s 60-prime bound](<https://github.com/ElVec1o/erdos307/tree/5dc4cf41412123aea72558b177ee5a4fc8ca343b>)
- [Idriss Olivier Bado on structural constraints](<https://doi.org/10.13140/RG.2.2.32245.54245>)
- [Israel and Rosen on MathOverflow](<https://mathoverflow.net/questions/320838/product-of-sum-of-reciprocals-of-prime-numbers>)
- [Seva on two-cycles](<https://mathoverflow.net/questions/323194/a-recursion-with-a-number-theoretic-function>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268392>)
