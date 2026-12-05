# Exact worst-case repetition thresholds for any finite number of rounds

Proof systems · 2026-12-03 · Research manuscript

**Question.** How many independent copies of a finite public-coin proof guarantee a specified round-by-round soundness error under AND repetition?

**Result.** For target error 0 < δ < 1 and per-round errors 0 ≤ pᵢ < 1, start with uᵣ = 1. Working backwards, uᵢ₋₁ is the least m with Pr[Bin(m, 1−pᵢ) < uᵢ] ≤ δ. A budget of u₀ copies suffices. A finite flag experiment attains the threshold when the probabilities can be sampled exactly.

**Verification.** Public working draft with a written proof. The formal companion proves the budget equivalence in the finite transcript model, including a matching flag experiment. The exact-copy criterion and the classical sum-check specialization have written proofs credited to Aries Yuangga’s group. The upstream submission is open.

**Method and credit.** Kapre and OpenAI Codex developed the recurrence for the original submission. Aries Yuangga’s group independently obtained it and gave a criterion for when exactly rk copies suffice and showed how classical finite-field sum-check attains the threshold. The draft develops those corollaries with that attribution. The public exchange contains an invitation to collaborate.

**In this archive.** [Exact thresholds for round-by-round soundness under parallel repetition](<../../solves/parallel-repetition/>)

## Sources

- [Bitan and coauthors, Remark 3](<https://eprint.iacr.org/2025/2152>)
- [Public four-page draft](<https://github.com/user-attachments/files/35855433/repetition.pdf>)
- [Independent derivation and two consequences](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/294#issuecomment-7334105105>)
- [Author’s draft and invitation](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/294#issuecomment-7405088259>)
