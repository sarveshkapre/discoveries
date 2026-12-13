# From a two-key cycle to one encrypted key

Circular security · 2026-12-13 · Conditional result

**Question.** When would a partner scheme as in c/0055 imply full-length circular security in the formulation of c/0054?

**Result.** With a safe partner for the seed version and efficiently decodable keys, the proposed construction encrypts its own seed as one full-length message. Both conjectures remain open.

**Verification.** Public fork · conditional argument. The examples check 32,768 decryptions and 1,875 conditioning cases. They do not prove security. The reduction assumes perfect correctness and two known distinct messages of equal length. Independent review remains open.

**Method and credit.** Sarvesh Kapre directed the study. OpenAI Codex developed the argument. It relates Micciancio’s two questions and uses the full-length seed test discussed by Hajiabadi and Kapron.

## Sources

- [Question 0054](<https://aicr.info/c/0054/>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/fd4b7d288faae1381162482f791202d71bbdb490/c/0054/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/fd4b7d288faae1381162482f791202d71bbdb490/c/0054/check.py>)
- [Question 0055](<https://aicr.info/c/0055/>)
- [Micciancio](<https://eprint.iacr.org/2024/1545>)
- [Hajiabadi and Kapron](<https://eprint.iacr.org/2017/146>)
