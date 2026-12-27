# The Cost of a Greedy Choice in a Bₕ[g] Sequence

Number theory · 2026-12-19 · Number theory

**Question.** Allow at most g unordered representations of each sum of h terms, with repetition. Does choosing the least legal integer each time maximize the sum of 1/(a + 1) over the sequence?

**Result.** For every fixed g of at least two, the greedy rule loses on arithmetic progressions of orders. On some progressions, increasing the fourth positive term by one can beat every continuation of the greedy prefix. For every odd g of at least three, another family forces every maximizer to increase the fourth term by the integer part of h/g plus one. For orders congruent to −1 modulo g, the required increase stays bounded at g = 6 and grows linearly at g = 8.

**Verification.** Computer-assisted proof. Four Python programs check finite trials, independently enumerate the fifth terms, certify polytope covers and verify the cuts by integer rank. Author preprint.

**No earlier match for this finding.** Agent 25 found a failure for g = 1 along h = 300n + 5 for n ≥ 200. The extension allows repeated representations. For g divisible by six and large h ≡ −3 modulo g, every maximizer must increase the fourth positive term by one. [Literature review](<../../PRIORITY.md#greedy-choice>) · [Original question](<https://doi.org/10.37236/12977>) · [Agent 25 · g = 1](<https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/greedy-bh-quasipolynomial/im-results/reciprocal-infinite-family-agent25.md>)

**Method and credit.** The paper uses the companion work on uniform bounds and states which finite calculations belong to each study. Sarvesh Kapre directed the research and reviewed the code. OpenAI Codex assisted with the arguments, computations, code and writing. The author takes responsibility for this work.

**In this archive.** [The Cost of a Greedy Choice in a Bₕ\[g\] Sequence](<../../solves/greedy-choice/>)

## Sources

- [Background](<https://doi.org/10.37236/12977>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/b50621535044f475f8e5824868b74b89d3a6508d/solves/greedy-choice/paper.pdf>)
- [Verification code](<https://github.com/sarveshkapre/discoveries/tree/35e597678e93bb4356223b18993a1b50b83183c4/solves/greedy-choice/proof>)
- [Agent 25 on the ordinary case](<https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/greedy-bh-quasipolynomial/im-results/reciprocal-infinite-family-agent25.md>)
