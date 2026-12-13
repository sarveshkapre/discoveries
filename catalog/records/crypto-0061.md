# Non-adaptive DDH with preprocessing

Generic group model · 2026-12-13 · Proposed bound

**Question.** In c/0061, what is the success probability for decisional Diffie–Hellman with S advice bits and T queries fixed before the challenge labels arrive?

**Result.** For prime order N, S advice bits and T fixed queries, the note proposes an upper bound of ½ + O((T² + ST log(2N))/N) in the permutation model. The projection and entropy estimates await independent review.

**Verification.** Public fork · finite checks only. The checker tests finite permutation identities and incidence bounds, with numerical tolerance for relative entropy. It does not establish the general theorem. The proposal assumes T ≥ 1 and counts input labels as queries.

**Method and credit.** Sarvesh Kapre directed the investigation. OpenAI Codex developed the argument in the model of Dinur, Keller and Marmor. The note groups parallel queries before applying an entropy bound.

## Sources

- [Original question](<https://aicr.info/c/0061/>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a7012db8caa858479906aa6aea5d1b70274fd318/c/0061/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a7012db8caa858479906aa6aea5d1b70274fd318/c/0061/check.py>)
- [Source paper](<https://eprint.iacr.org/2025/783>)
