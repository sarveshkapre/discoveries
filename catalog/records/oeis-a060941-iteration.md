# Failure at seven of the iterated Duchon supercongruence

Enumerative combinatorics · 2026-12-05 · Counterexample

**Question.** Does the supercongruence proposed for the iterates of the Duchon path numbers hold at every prime at least seven?

**Result.** The second sequence has values 2 at index 1 and 4,425,312,797/20 at index 7. Their difference is 2 modulo 7, contradicting the predicted equality modulo 343.

**Verification.** Checked with Lean and exact rational arithmetic. The iterated counterexample is formalized. The general positive theorem in the manuscript is credited prior work. Independent specialist review and historical priority for the counterexample are unconfirmed.

**Community update.** Left to Solve credits nnkostov with the reviewed proof of the first congruence for primes p ≥ 7. This counterexample concerns the next iteration. [Left to Solve](<https://lefttosolve.com/p/oeis-a060941>) · [Lean proof](<https://github.com/lefttosolve2/open-math-agents/pull/51515>)

**Method and credit.** Peter Bala proposed the iteration in OEIS A060941. Roberto Blanco Gómez established the preceding supercongruences and identified the Duchon iterates as open. Sarvesh Kapre directed the AI-assisted investigation. The Lean package credits the upstream path definitions and the residue-block lemmas.

**In this archive.** [A counterexample to iterated Duchon supercongruences](<../../solves/iterated-duchon-transform/>)

## Sources

- [Original conjecture](<https://oeis.org/A060941>)
- [Earlier positive theorem](<https://doi.org/10.5281/zenodo.23433600>)
- [Left to Solve record of the prime-level result](<https://lefttosolve.com/p/oeis-a060941>)
