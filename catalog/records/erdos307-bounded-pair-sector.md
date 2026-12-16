# A restriction on the largest two primes in a 60-prime solution

Number theory · 2026-12-15 · Finite exclusion

**Question.** Can the reciprocal sums of two prime sets multiply to one if the union has 60 primes and its smallest 59 have reciprocal sum below two?

**Result.** No. Two traversals cover 17,008,215 nonempty families. Testing quadratic residues through 103 leaves eight supports, and each fails at 107, 109 or 113.

**Verification.** Two complete enumerations. The larger prime is at most 113,698,667 in this range. The earlier additional Jacobi filter left four candidates. Both current traversals omit it. The case above two on the first 59 remains.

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
