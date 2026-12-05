# Randomness for perfectly private XOR

Secure multiparty computation · 2026-11-29 · Partial result

**Question.** How many fresh random bits are needed to compute XOR privately against t participants?

**Result.** Gives a sequential construction with O(t² + t log(n/t)) online coins. Together with an existing lower bound this is tight in order when t ≥ log n.

**Verification.** Under review.

**Method and credit.** Sarvesh Kapre directed the work. OpenAI Codex developed the proof and finite checks.

## Sources

- [Original question](<https://aicr.info/c/0087/>)
- [GitHub submission](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/272>)
- [Source paper](<https://eprint.iacr.org/2022/799>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/ea5fe43d6a97877a91827b705786078560921b3a/c/0087/pdf/proof.pdf>)
