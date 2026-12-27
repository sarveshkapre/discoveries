# Powers of three in A396846

Integer sequences · 2026-12-06 · Replication

**Question.** Which coefficients in Hanna’s sequence survive reduction modulo three?

**Result.** The residue of A396846(n) is 1 at powers of three and 0 everywhere else.

**Verification.** Lean and kernel checks reported for all indices. Separate recurrence check through 4,096.

**Earlier solution.** A September 13 TruReTuring note on the modulo-eight conjecture explicitly derives F = x + F³ and proves uniqueness, giving this modulo-three rule. Kapre supplies a separate all-index Lean proof. Volkopat also preceded the companion A397245 result. [Literature review](<../../PRIORITY.md#oeis-a396846-mod-three>) · [OEIS A396846](<https://oeis.org/A396846>) · [September derivation](<https://github.com/the-omega-institute/trureturing/blob/27ddd50e6105af0af1e0fb4867e07bb63280d168/Library/Recurrence/hanna2026a396846.md#L17-L33>) · [Ternary support lemma](<https://github.com/the-omega-institute/trureturing/blob/c3a6d4fbfcfa028d8a9b9f3c4f6309022f6d26fc/D5/S3/Arith/TernaryTraceSupport.lean>) · [Volkopat · A397245](<https://github.com/lefttosolve2/open-math-agents/pull/33222>) · [Kapre’s Lean proof](<https://github.com/sarveshkapre/discoveries/blob/3fe4a25cd44f7ea54d8a8e7c676268b5d0072661/solves/hanna-factorial-limit/Congruences.lean>)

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
