# A square divisor of a primorial-weighted Bernoulli sum

Number theory · 2026-12-26 · Counterexample

**Question.** Are all terms of Luschny’s primorial-weighted Bernoulli sum squarefree from index 7 onwards?

**Result.** No. The term at index 1589 is divisible by 1709² and is nonzero modulo 1709³. The related sign variant A403965 remains outside this result.

**Verification.** Lean proof from the rational definition and an independent modular check. Author preprint. The main declarations are PrimBern.conjecture_false in BernFinal.lean and PrimBern.valuation_two in BernResidue.lean. The certificate checks the prime, signed integer value, residue and exact exponent at index 1589 directly from the rational polynomial definition.

**Method and credit.** Sarvesh Kapre directed the investigation and reviewed the preprint. OpenAI Codex found the counterexample, checked it by two methods, wrote the Lean proof and drafted the note.

**In this archive.** [A square divisor of a primorial-weighted Bernoulli sum](<../../solves/bernoulli-square/>)

## Sources

- [Peter Luschny, OEIS A403966](<https://oeis.org/A403966>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/bernoulli-square/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/bernoulli-square>)
- [Zenodo preprint](<https://doi.org/10.5281/zenodo.25661839>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.primorial-bernoulli-sum-square-divisor>)
