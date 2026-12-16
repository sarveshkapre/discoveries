# Information in a maximizing shift and its stored value

Information theory · 2026-12-15 · Information bound

**Question.** Can the sum of transcript mutual informations grow faster than the number of stored bits?

**Result.** Yes. Storing a maximizing shift and the value there takes at most twice the ceiling of log base 2 of n in bits. Summed information is at least (1 − o(1))(log n)² / log log n nats.

**Verification.** Proof and enumeration. The maximum-shift facts are due to Czumaj, Kontogeorgiou and Paterson. Different starts may reveal the same information.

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
