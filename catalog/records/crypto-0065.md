# The cost of refreshing a broadcast group

Cryptography · 2026-12-15 · Partial result

**Question.** Does an implicit roster make group refresh sublinear in Construction 5.10?

**Result.** The note proposes a sender lower bound of one query per member for an exact fresh aggregate and a combined N²/r lower bound for N separate recipients with verification rank r.

**Verification.** Under review. The second bound assumes the original message and no shared online answers. Lean covers six finite steps. The general refresh question stays open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks.

## Sources

- [Original question](<https://aicr.info/c/0065/>)
- [GitHub PR #329](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/329>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/ae0b606e6adb53d6d1d8522e29cac12a72403836/c/0065/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/ae0b606e6adb53d6d1d8522e29cac12a72403836/c/0065/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/ae0b606e6adb53d6d1d8522e29cac12a72403836/c/0065/latex/proof.tex>)
- [Lean · Refresh.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/ae0b606e6adb53d6d1d8522e29cac12a72403836/c/0065/lean/Refresh.lean>)
- [Construction 5.10](<https://opencryptology.org/2026/1677/versions/20261112T213510Z.pdf#page=38>)
