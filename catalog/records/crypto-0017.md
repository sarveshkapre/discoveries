# Public hints and query budgets in a garbling compiler

Cryptography · 2026-12-15 · Partial result

**Question.** What query costs arise for a public helper under the added simulation requirement?

**Result.** The note proposes matching worst-case and expected bounds on one family and examines the error convention in Appendix A of Garg et al.

**Verification.** Under review. Lean covers a finite decision-tree bound. The oracle argument awaits review. The general polynomial-round separation remains open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks. The scheduling principle is due to Righter and Shanthikumar.

## Sources

- [Original question](<https://aicr.info/c/0017/>)
- [GitHub PR #334](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/334>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/bc7cd99a1d0c29512acf594d93693cc4dcb59bba/c/0017/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/bc7cd99a1d0c29512acf594d93693cc4dcb59bba/c/0017/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/bc7cd99a1d0c29512acf594d93693cc4dcb59bba/c/0017/latex/proof.tex>)
- [Lean · PublicHelper.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/bc7cd99a1d0c29512acf594d93693cc4dcb59bba/c/0017/lean/PublicHelper.lean>)
- [Garg et al., Appendix A](<https://eprint.iacr.org/2018/555.pdf#page=49>)
- [Righter and Shanthikumar](<https://doi.org/10.2307/3214728>)
