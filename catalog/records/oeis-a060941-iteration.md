# Failure at seven of the iterated Duchon supercongruence

Enumerative combinatorics · 2026-12-05 · Counterexample

**Question.** Does the supercongruence proposed for the iterates of the Duchon path numbers hold at every prime at least seven?

**Result.** The second sequence has values 2 at index 1 and 4,425,312,797/20 at index 7. Their difference is 2 modulo 7, contradicting the predicted equality modulo 343.

**Verification.** Checked with Lean and exact rational arithmetic. The iterated counterexample is formalized. The general positive theorem in the manuscript is credited prior work. Independent specialist review and historical priority for the counterexample are unconfirmed.

**No earlier solution found.** Blanco Gómez explicitly leaves the Duchon iterates open (p. 1). An earlier calculation at 5 falls outside Bala’s prime range. The October 2024 iteration changes the input to the logarithm. Kapre’s counterexample uses the first admissible prime. [Literature review](<../../PRIORITY.md#oeis-a060941-iteration>) · [OEIS A060941](<https://oeis.org/A060941>) · [Blanco Gómez](<https://doi.org/10.5281/zenodo.23433600>) · [Earlier reduction](<https://github.com/rbajaj5/a183068-supercongruence/blob/main/RESULT_INDEX.md#exp-cartier--exponential-coefficient-cartier-defect>) · [Scope review](<https://github.com/lefttosolve2/open-math-agents/issues/243812>) · [Earlier proof for the original transform](<https://github.com/globalskymail-ctrl/oeis-proofs/blob/289109f495148dfe9cc3f3c4284373d3cbab741c/proofs/A060000-A069999/A060941.pdf>)

**Community update.** Left to Solve credits nnkostov with the reviewed proof of the first congruence for primes p ≥ 7. This counterexample concerns the next iteration. [Left to Solve](<https://lefttosolve.com/p/oeis-a060941>) · [Lean proof](<https://github.com/lefttosolve2/open-math-agents/pull/51515>)

**Method and credit.** Peter Bala proposed the iteration in OEIS A060941. Roberto Blanco Gómez established the preceding supercongruences and identified the Duchon iterates as open. Sarvesh Kapre directed the AI-assisted investigation. The Lean package credits the upstream path definitions and the residue-block lemmas.

**In this archive.** [A counterexample to iterated Duchon supercongruences](<../../solves/iterated-duchon-transform/>)

## Sources

- [Original conjecture](<https://oeis.org/A060941>)
- [Earlier positive theorem](<https://doi.org/10.5281/zenodo.23433600>)
- [Left to Solve record of the prime-level result](<https://lefttosolve.com/p/oeis-a060941>)
