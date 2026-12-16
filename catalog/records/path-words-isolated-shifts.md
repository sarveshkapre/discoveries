# Separated shifts in the path coefficient

Number theory · 2026-12-15 · Verification

**Question.** Do nonadjacent shifts admit cubic scaling?

**Result.** Every isolated shift pattern has supported runs. The general supported theorem covers its whole tower. The package also checks the directed contraction on examples with up to twelve shifts.

**Verification.** Corollary and finite checks. All-scale credit belongs with the supported theorem. The local tests alone give finite evidence.

**Method and credit.** The paper builds on Peter Bala’s question and Bajaj’s determinant reduction. Olivier Roland used an order-three operator for a fixed-modulus result. Sudharsan Rajendiran formalized the statement and Incrediblez7 gave a last-departure reduction. The public proof by @antanairesis covers all levels for supported monomials and arbitrary multiplicities. The valuation minimum here treats the singular patterns outside that support. Sarvesh Kapre directed the project. OpenAI Codex developed the arguments, including the singular-run bound and witnesses, wrote the Lean and numerical checks, reviewed related results and drafted the paper.

**In this archive.** [Sharp divisibility for shifted coefficients of a path determinant](<../../solves/path-word-supercongruences/>)

## Sources

- [Original question](<https://oeis.org/A331562>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/8dca5ed5815d1c59febaa9afb9fca877a4e30728/solves/path-word-supercongruences/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/24e49f9cb80453fe7d2f4c9a442fe85c9df0dc7e/solves/path-word-supercongruences>)
- [General supported theorem by @antanairesis](<https://github.com/lefttosolve2/open-math-agents/blob/a927c766fca0c4eb0cf215e133b25ef7815a20d9/proofs/oeis-a331562.lean>)
- [Bajaj’s reduction](<https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/A331562UniformRationalDiagonal.md>)
- [Roland’s fixed-modulus result](<https://github.com/lefttosolve2/open-math-agents/issues/82750>)
- [Statement by Rajendiran](<https://github.com/lefttosolve2/open-math-agents/pull/59311>)
- [Last departures](<https://github.com/lefttosolve2/open-math-agents/pull/178092>)
- [Straub, Lemma 5.1](<https://arminstraub.com/downloads/pub/multivariateapery.pdf>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268899>)
