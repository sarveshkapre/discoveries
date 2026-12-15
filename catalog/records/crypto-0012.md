# Pairwise error under sparse mixing

Symmetric cryptography · 2026-12-15 · Partial result

**Question.** When does a comparison of two-input mixing errors survive unequal intervening runs?

**Result.** For the branch-17 map, the note proposes a strict two-input error comparison from round 24 onward if consecutive retained interior mixing positions are at least four apart.

**Verification.** Under review. Lean covers inequalities. The matrix argument awaits review. The claim excludes standard AES diffusion, higher orders and shorter spacings.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks.

## Sources

- [Original question](<https://aicr.info/c/0012/>)
- [GitHub PR #331](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/331>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/b3855c80cc1854bfbe1d6436cdddecfb0d77bca3/c/0012/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/b3855c80cc1854bfbe1d6436cdddecfb0d77bca3/c/0012/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/b3855c80cc1854bfbe1d6436cdddecfb0d77bca3/c/0012/latex/proof.tex>)
- [Lean · Cone.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/b3855c80cc1854bfbe1d6436cdddecfb0d77bca3/c/0012/lean/Cone.lean>)
