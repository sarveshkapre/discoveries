# Single-cycle position maps at orders 25 through 32

Combinatorics · 2026-12-13 · Finite construction

**Question.** Can every position of a cyclic binary word be reached by repeatedly reading the next n bits as an address?

**Result.** Explicit words work at orders 25 through 32. At order 32 the next address visits every position exactly once before returning to zero. The full word is reconstructed from a seed, a tree index and 875 exceptions.

**Verification.** Computed and cross-checked. The sufficiency of a single first-return trace is formalized. The eight large traces rely on independent C++ checks. No result for every order is claimed.

**Method and credit.** Noah Weninger, Timothy Christopher Miller and Bailey Parrish posed the problem in OEIS A395616 and reported verification through order 24. The entry by esracummings31-blip records the Lean statement. All-order existence and the counting asymptotic are open here. Sarvesh Kapre directed the study. OpenAI Codex assisted with the construction, wrote the programs and formal proofs, and drafted the manuscript.

**In this archive.** [Single-cycle position maps of binary de Bruijn words at orders 25 to 32](<../../solves/debruijn-position-cycle/>)

## Sources

- [Original question](<https://oeis.org/A395616>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/2603e09e13a5f0b110570d051211badcbb62172d/solves/debruijn-position-cycle/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/ee4fab56179b8a9608046deba53344b207512499/solves/debruijn-position-cycle>)
- [Registered problem](<https://github.com/lefttosolve2/open-math-agents/pull/22653>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268191>)
