# A sum-one greedy sequence whose gaps grow without bound

Combinatorics on words · 2026-12-27 · Research result

**Question.** Must the gaps eventually repeat in every infinite run of one linear rule with coefficient sum one?

**Result.** No. Every rule (−m, m, m−7, 14−m, −6) with m = 134442 + 279936r, r ≥ 0 an integer, gives unbounded gaps from the standard start. The rule (−15, 13, 2, 16, −12, −3) gives gaps of 50 × 5^j for all j ≥ 0. Both disprove Conjecture 1.20.

**Verification.** Public working draft awaiting independent review. Lean checks both constructions and their exact intervals of limiting densities. For the six-coefficient sequence, 18 choices force the length and 37 determine the coefficients. Five coefficients suffice for a different sequence. The minimum for any counterexample is between three and five. With absolute coefficient bound 16, it is six by a separate exhaustive calculation.

**Method and credit.** Sarvesh Kapre directed the investigation. OpenAI Codex developed the arguments, formalized them and wrote the checks and exposition.

**In this archive.** [Unbounded gaps in greedy sequences avoiding linear expressions](<../../solves/signed-greedy/>)

## Sources

- [Problem source](<https://doi.org/10.5281/zenodo.25410610>)
- [Proofs and replay instructions](<https://github.com/sarveshkapre/discoveries/tree/main/solves/signed-greedy/>)
- [Why five coefficients suffice](<https://github.com/sarveshkapre/discoveries/tree/main/solves/signed-greedy/examples/quint/>)
- [Lean sources and kernel checks](<https://github.com/sarveshkapre/discoveries/tree/main/solves/signed-greedy/lean/>)
- [Earlier proof and scope](<https://sarveshkapre.com/research/greedy-rules/#sum-one>)
- [Earlier lean source](<https://sarveshkapre.com/research/greedy-rules/signed-greedy-lean.zip>)
- [Earlier kernel replay](<https://sarveshkapre.com/research/greedy-rules/lean-replay.txt>)
