# Powers of three in A396846

Integer sequences · 2026-12-06 · Formal proof

**Question.** Which coefficients in Hanna’s sequence survive reduction modulo three?

**Result.** The residue of A396846(n) is 1 at powers of three and 0 everywhere else.

**Verification.** Lean and kernel checks reported for all indices. Separate recurrence check through 4,096.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex assisted with the reasoning, implementation and checks. The linked revision records dependencies and prior work.

**In this archive.** [A factorial asymptotic for A396846](<../../solves/hanna-factorial-limit/>) · [Two modulo-three classifications for Hanna’s logarithmic recurrence](<../../solves/hanna-mod-three/>)

## Sources

- [Paper](<https://sarveshkapre.com/papers/hanna-mod-three/>)
- [Original sequence](<https://oeis.org/A396846>)
- [PR #27](<https://github.com/sarveshkapre/discoveries/pull/27>)
- [Proof and scope](<https://github.com/sarveshkapre/discoveries/blob/3fe4a25cd44f7ea54d8a8e7c676268b5d0072661/solves/hanna-factorial-limit/README.md>)
- [Note](<https://github.com/sarveshkapre/discoveries/blob/3fe4a25cd44f7ea54d8a8e7c676268b5d0072661/solves/hanna-factorial-limit/paper.tex>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.hanna-logarithmic-recurrence-modulo-three>)
- [Zenodo preprint](<https://doi.org/10.5281/zenodo.25665280>)
