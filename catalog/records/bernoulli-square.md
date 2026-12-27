# A square divisor of a primorial-weighted Bernoulli sum

Number theory · 2026-12-26 · Replication

**Question.** Are all terms of Luschny’s primorial-weighted Bernoulli sum squarefree from index 7 onwards?

**Result.** No. The term at index 1589 is divisible by 1709² and is nonzero modulo 1709³. The related sign variant A403965 remains outside this result.

**Verification.** Lean proof from the rational definition and an independent modular check. Author preprint. The main declarations are PrimBern.conjecture_false in BernFinal.lean and PrimBern.valuation_two in BernResidue.lean. The certificate checks the prime, signed integer value, residue and exact exponent at index 1589 directly from the rational polynomial definition.

**Earlier solution.** Two December 24 sources already use index 1,589 and prime 1,709. Pudipeddi’s Lean file proves nonsquarefreeness. The Nontheorems calculation also gives the exact exponent two. Kapre’s December 26 certificate verifies the same witness. [Literature review](<../../PRIORITY.md#bernoulli-square>) · [OEIS A403966](<https://oeis.org/A403966>) · [Pudipeddi’s Lean proof](<https://github.com/sivapudipeddi/oeis-conjecture-proofs/blob/59ba1877971e9a59f3f3911e65a26ce10e573959/lean/A403966.lean>) · [Nontheorems · first record](<https://github.com/nahatav/nontheorems/commit/28345a9002216a05e997a485423dfa7ad6323531>) · [Exact calculation](<https://github.com/nahatav/nontheorems/blob/4bcc86c068715ca5b749779b15640f63310ba2ca/notes/oeis-a403966.md>)

**Method and credit.** Sarvesh Kapre directed the investigation and reviewed the preprint. OpenAI Codex found the counterexample, checked it by two methods, wrote the Lean proof and drafted the note.

**In this archive.** [A square divisor of a primorial-weighted Bernoulli sum](<../../solves/bernoulli-square/>)

## Sources

- [Peter Luschny, OEIS A403966](<https://oeis.org/A403966>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/bernoulli-square/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/bernoulli-square>)
- [Zenodo preprint](<https://doi.org/10.5281/zenodo.25661839>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.primorial-bernoulli-sum-square-divisor>)
