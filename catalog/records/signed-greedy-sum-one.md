# A sum-one greedy sequence whose gaps grow without bound

Combinatorics on words · 2026-12-27 · Research result

**Question.** Must the gaps eventually repeat in every infinite run of one linear rule with coefficient sum one?

**Result.** No. For (−15, 13, 2, 16, −12, −3) the gaps include 50 × 5^j for every j ≥ 0. This disproves Conjecture 1.20. A divisibility condition still guarantees periodicity, including for every two-term rule.

**Verification.** Public working draft awaiting independent review. Lean verifies the prescribed start, survival, geometric jumps and the full interval of limiting densities. The first 18 terms force six coefficients for this sequence and the first 37 determine the rule. Five coefficients can produce an arbitrarily long wait for a periodic tail. The minimum length for any counterexample remains open.

**Method and credit.** Sarvesh Kapre directed the investigation. OpenAI Codex developed the arguments, formalized them and wrote the checks and exposition.

**In this archive.** [Unbounded gaps in greedy sequences avoiding linear expressions](<../../solves/signed-greedy/>)

## Sources

- [Problem source](<https://doi.org/10.5281/zenodo.25410610>)
- [Proofs and replay instructions](<https://github.com/sarveshkapre/discoveries/tree/main/solves/signed-greedy/>)
- [Lean sources and kernel checks](<https://github.com/sarveshkapre/discoveries/tree/main/solves/signed-greedy/lean/>)
- [Earlier proof and scope](<https://sarveshkapre.com/research/greedy-rules/#sum-one>)
- [Earlier lean source](<https://sarveshkapre.com/research/greedy-rules/signed-greedy-lean.zip>)
- [Earlier kernel replay](<https://sarveshkapre.com/research/greedy-rules/lean-replay.txt>)
