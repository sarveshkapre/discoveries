# Csirmaz’s conjecture on perfect secret-sharing duality

Secret sharing · 2026-12-05 · Research result

**Question.** Does duality preserve the optimal largest share-to-secret entropy ratio in perfect secret sharing?

**Result.** A connected access structure on 175 participants has infimum 1. Its connected dual has infimum at least 1926/1925. This disproves Conjecture 1. Attainment of the primal infimum and the exact dual optimum remain open.

**Verification.** Lean checked. Local reconstruction and kernel replay of all 64 modules. Independent human peer review and historical priority remain unconfirmed. Author preprint. The December 5 journal submission is closed.

**No earlier solution found.** Peng’s December 16 preprint credits Kapre and gives a smaller example with nine participants. Lasri independently dates Kapre’s manuscript to December 5 and credits Theorem 1. The ideality question in Conjecture 2 is separate. [Literature review](<../../PRIORITY.md#csirmaz-connected-perfect>) · [Original question](<https://arxiv.org/abs/1909.13663>) · [Peng, Dec 16](<https://hexagonmath.org/2612.02757v1>) · [Lasri, pp. 2 and 32](<https://hexagonmath.org/pdf/2612.06235v1#page=2>)

**Recorded outcome.** Counterexample to Conjecture 1.

**Method and credit.** Csirmaz supplied the original rank data and the almost-perfect example. The 175-participant construction uses a separate secret and exact schemes. ChatGPT and Codex contributed to the construction, argument, formalization and writing.

**In this archive.** [Duality can increase the complexity of perfect secret sharing](<../../solves/csirmaz-duality/>)

## Sources

- [Original conjecture](<https://arxiv.org/abs/1909.13663>)
- [Paper](<https://github.com/sarveshkapre/discoveries/blob/main/solves/csirmaz-duality/paper.pdf>)
- [Lean sources](<https://github.com/sarveshkapre/discoveries/tree/main/solves/csirmaz-duality/formal/src>)
- [Replay](<https://github.com/sarveshkapre/discoveries/blob/main/solves/csirmaz-duality/formal/replay.log>)
- [Prior statistical separation](<https://eprint.iacr.org/2025/368>)
- [Subsequent work by Xuyang Peng](<https://hexagonmath.org/2612.02757v1>)
