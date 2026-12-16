# Repeated leading eigenvalues for cyclic translations

Information theory · 2026-12-15 · Numerical correction

**Question.** Why did the earlier numerical table give different leading pairs?

**Result.** The iterative estimates missed a copy of the top eigenvalue at orders 5 through 8. The dense Gram calculation finds multiplicities 4, 2, 6 and 2 at tolerance 10⁻⁸.

**Verification.** Spectral computation. All fourteen largest values agree within 10⁻¹⁰. A second matrix in permutation coordinates checks both leading values in every order-five example.

**Method and credit.** Dinur, Keller and Marmor identified the adaptive composition. Czumaj, Kontogeorgiou and Paterson established the maximum-shift strategy and load asymptotic. The estimates concern information in these specific channels. The general cryptographic conjecture remains outside their scope. Sarvesh Kapre used ChatGPT and OpenAI Codex to develop the arguments, prepare and check the programs and Lean proofs, and draft and revise the paper.

**In this archive.** [Sharp information amplification in two-query permutation channels](<../../solves/two-query-permutation-channels/>)

## Sources

- [Dinur, Keller and Marmor](<https://arxiv.org/abs/2505.00894v3>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/c84c0a4074ad9fc6c5a8d8af33446921af90c492/solves/two-query-permutation-channels/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/fe24ef5eb7e7d8dec16bdeb81d30d95142ba6918/solves/two-query-permutation-channels>)
- [Carlen, Lieb and Loss](<https://arxiv.org/abs/math/0508096>)
- [Czumaj, Kontogeorgiou and Paterson](<https://doi.org/10.1002/rsa.21114>)
- [Anantharam and coauthors](<https://arxiv.org/abs/1304.6133>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269415>)
