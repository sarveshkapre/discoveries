# Sharp two-round repetition of public-coin proofs

Proof systems · 2026-11-29 · Proof submission

**Question.** Does parallel repetition amplify round-by-round soundness at the proposed rate?

**Result.** For two rounds with base error 1/8, the worst six-copy error is 389/131072, above the proposed 1/512. Seven independent copies attain 1/512, and seven are necessary in the worst case.

**Verification.** Under review. The formal companion also proves the exact seven-copy threshold for two eight-symbol rounds.

**Method and credit.** Sarvesh Kapre directed the investigation. OpenAI Codex developed the example and checks for the November 29 submission. Aries Yuangga’s group reported independently finding the same example and backward recurrence.

**In this archive.** [Exact thresholds for round-by-round soundness under parallel repetition](<../../solves/parallel-repetition/>)

## Sources

- [Original question](<https://aicr.info/c/0077/>)
- [GitHub submission](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/294>)
- [Source paper](<https://eprint.iacr.org/2025/2152>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/fda4ce37168869faa33d131cdd4ebabd8c3f7dc8/c/0077/pdf/coins.pdf>)
- [Lean artifact](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/fda4ce37168869faa33d131cdd4ebabd8c3f7dc8/c/0077/lean/CoinRepetition.lean>)
- [Independent check](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/294#issuecomment-7334105105>)
- [Four-page follow-up draft](<https://github.com/user-attachments/files/35855433/repetition.pdf>)
