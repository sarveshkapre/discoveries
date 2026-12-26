# The residue two in A397245

Integer sequences · 2026-12-06 · Formalization

**Question.** When does the companion sequence have residue two modulo three?

**Result.** A397245(n) ≡ 2 (mod 3) exactly when n + 2 = 3ᵃ + 3ᵇ for nonnegative integers a < b.

**Verification.** Lean-checked criterion for residue two. The full classification of all residues has a separate written argument and a finite check through 4,096.

**Community update.** Volkopat’s earlier Lean proof covers both nonzero residues. Left to Solve classifies it as a known result. Kapre separately formalized the residue-two case. [Left to Solve](<https://lefttosolve.com/p/oeis-a397245>) · [Lean proof](<https://github.com/lefttosolve2/open-math-agents/pull/33222>)

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex assisted with the reasoning, implementation and checks. The linked revision records dependencies and prior work.

**In this archive.** [A factorial asymptotic for A396846](<../../solves/hanna-factorial-limit/>) · [Two modulo-three classifications for Hanna’s logarithmic recurrence](<../../solves/hanna-mod-three/>)

## Sources

- [Paper](<https://sarveshkapre.com/papers/hanna-mod-three/>)
- [Original sequence](<https://oeis.org/A397245>)
- [PR #27](<https://github.com/sarveshkapre/discoveries/pull/27>)
- [Proof and scope](<https://github.com/sarveshkapre/discoveries/blob/3fe4a25cd44f7ea54d8a8e7c676268b5d0072661/solves/hanna-factorial-limit/README.md>)
- [Note](<https://github.com/sarveshkapre/discoveries/blob/3fe4a25cd44f7ea54d8a8e7c676268b5d0072661/solves/hanna-factorial-limit/paper.tex>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.hanna-logarithmic-recurrence-modulo-three>)
- [Zenodo preprint](<https://doi.org/10.5281/zenodo.25665280>)
