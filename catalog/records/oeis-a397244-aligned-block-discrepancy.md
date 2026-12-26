# Sharp imbalance in ternary blocks

Integer sequences · 2026-12-12 · Formal bound

**Question.** How far apart can the counts of residues one and two be in an aligned block of A397244?

**Result.** On [h·3ᵏ,(h+1)·3ᵏ), the maximum absolute count difference over h ≥ 0 is 1 for k = 0, 1 + 2^(k−1) for odd k, and 2^(k−1) + 2^(k/2−1) for positive even k. The maxima occur at h = 0 for odd k and h = 8 for positive even k.

**Verification.** Lean replay passed for the aligned-block bound and attainment. The arbitrary-interval asymptotics remain a written deduction only. The last commit after the successful run changed only the artifact manifest. No independent kernel replay is claimed.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex assisted with the reasoning, implementation and checks. The linked revision records dependencies and prior work.

**In this archive.** [The modulo-three generating series of OEIS A397244](<../../solves/hanna-a397244-mod-three/>)

## Sources

- [Paper](<https://sarveshkapre.com/papers/hanna-a397244-mod-three/>)
- [Original sequence](<https://oeis.org/A397244>)
- [PR #30](<https://github.com/sarveshkapre/discoveries/pull/30>)
- [Proof and scope](<https://github.com/sarveshkapre/discoveries/blob/e319725dc6e01328ca39311b23405c2f6054a185/solves/hanna-a397244-mod-three/INTERVALS.md>)
- [Lean CI](<https://github.com/sarveshkapre/discoveries/actions/runs/48918062988>)
- [Base PR #29](<https://github.com/sarveshkapre/discoveries/pull/29>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.ternary-residue-imbalance-automaton>)
- [Zenodo preprint](<https://doi.org/10.5281/zenodo.25665247>)
