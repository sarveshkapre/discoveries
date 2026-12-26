# Hanna’s generating series modulo three

Integer sequences · 2026-12-11 · Formal proof

**Question.** What determines all coefficients of A397244 modulo three?

**Result.** Over the field of three elements the ordinary series satisfies C(x) = 1 + x + x³/C(x³). Thus a(n) is divisible by three if n > 1 and 3 does not divide n. The base-three digit block 111 also forces a zero residue.

**Verification.** Lean proof from the defining integer diagonal. The separate parity conjecture remains outside this claim.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex assisted with the reasoning, implementation and checks. The linked revision records dependencies and prior work.

**In this archive.** [The modulo-three generating series of OEIS A397244](<../../solves/hanna-a397244-mod-three/>)

## Sources

- [Paper](<https://sarveshkapre.com/papers/hanna-a397244-mod-three/>)
- [Original sequence](<https://oeis.org/A397244>)
- [PR #29](<https://github.com/sarveshkapre/discoveries/pull/29>)
- [Proof and scope](<https://github.com/sarveshkapre/discoveries/blob/01174535963e1bf14b4856a2e54e88e17f08a9da/solves/hanna-a397244-mod-three/README.md>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.ternary-residue-imbalance-automaton>)
- [Zenodo preprint](<https://doi.org/10.5281/zenodo.25665247>)
