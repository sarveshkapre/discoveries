# Young’s polygon formula for odd primes and orders without small prime factors

Discrete geometry · 2026-12-13 · Partial result

**Question.** How many regions arise when each vertex of a regular odd polygon is joined to every nonincident side midpoint?

**Result.** If N = 2n + 1 ≥ 3, the number is at most nN(4n² − 3n + 5)/3. Equality holds if N ≤ 255 or if its least prime factor is at least 29. The remaining cases here are odd composite orders above 255 divisible by a prime at most 23.

**Verification.** Computer-assisted proof. The symbolic and finite checks have separate replay programs. Lean confirms algebraic steps and counting identities. Neither the whole theorem nor the traversal has been formalized.

**Method and credit.** Thomas Young proposed the count in 2019. R. J. Mathar illustrated the small dissections. prbuckley contributed a formal statement of the question. Poonen and Rubinstein studied ordinary diagonals. The midpoint problem has a different determinant. Historical priority of this partial result remains unverified. Sarvesh Kapre directed the investigation. OpenAI Codex developed the arguments and computations, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [Young’s polygon dissection for odd primes and orders with no small prime factors](<../../solves/young-odd-polygon-faces/>)

## Sources

- [Original question](<https://oeis.org/A320422>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/d00efbcaa8584af20ce76036189429cbfb4355c2/solves/young-odd-polygon-faces/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/064445cc2c787c45016fe671a368e93f64ca36a7/solves/young-odd-polygon-faces>)
- [Mathar’s figures](<https://oeis.org/A320422/a320422.pdf>)
- [Formal statement](<https://github.com/lefttosolve2/open-math-agents/pull/116426>)
- [Ordinary diagonals](<https://arxiv.org/abs/math/9508209>)
- [Vanishing sums](<https://arxiv.org/abs/math/9511209>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25227674>)
