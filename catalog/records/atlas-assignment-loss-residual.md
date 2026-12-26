# How much interaction does a lower loss require?

Combinatorics · 2026-12-15 · Score interactions

**Question.** On a Latin square test, what minimum root mean square interaction is compatible with mean loss ℓ in nats?

**Result.** The minimum is the larger of zero and √(n−1)/n times log((n−1)/(exp(ℓ)−1)). A balanced n by n Latin square already preserves the additive loss floor log n.

**Verification.** Written proof. The scale concerns effective scores before softmax, with the mean over labels removed in each cell.

**Method and credit.** Rhoades proved the dimension formula. Harremoës studied rate distortion on compact groups. Bristiel and Caputo proved the entropy inequality. The paper also cites earlier work on Latin squares, difference bases and local normalization. The examples use synthetic data. Sarvesh Kapre directed the study. OpenAI Codex assisted with derivations, searches, the Lean formalization, verification code and drafting.

**In this archive.** [Sharp limits for additive scores on permutation tests](<../../solves/additive-assignment-benchmarks/>)

## Sources

- [Rhoades on permutation statistics](<https://doi.org/10.1017/fms.2024.75>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/396f24bdba39b716d1b766f348cdf5806313fb8f/solves/additive-assignment-benchmarks/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/ec5bf1dfa5ec8013667c57b51c023e84143590ee/solves/additive-assignment-benchmarks>)
- [Harremoës on rate distortion](<https://doi.org/10.3390/e11020222>)
- [Bristiel and Caputo](<https://arxiv.org/abs/2109.06009>)
- [Kemperman on uniqueness](<https://msp.org/pjm/1991/148-2/pjm-v148-n2-p06-p.pdf>)
- [Latin critical sets](<https://doi.org/10.3934/math.2021017>)
- [Banakh and Gavrylkiv](<https://arxiv.org/abs/1704.02471>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25649651>)
