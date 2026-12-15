# Injective key encodings and efficient recovery

Circular security · 2026-12-15 · Conditional result

**Question.** Do the key-encoding conditions of c/0054 and c/0055 require efficient recovery?

**Result.** The submission distinguishes an injective encoding on generated keys from the efficient decryption operation required in Micciancio’s Definition 10.

**Verification.** Under review. Lean covers eight results including injectivity. The conditional reductions assume perfect correctness and two known distinct equal-length messages. Both questions remain open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks.

## Sources

- [Original question](<https://aicr.info/c/0054/>)
- [GitHub PR #326](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/326>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d591184294db257c8a97abc74dfa6b416013a4c7/c/0054/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d591184294db257c8a97abc74dfa6b416013a4c7/c/0054/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d591184294db257c8a97abc74dfa6b416013a4c7/c/0054/latex/proof.tex>)
- [Lean · Labels.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d591184294db257c8a97abc74dfa6b416013a4c7/c/0054/lean/Labels.lean>)
- [Lombardi and Schaeffer, p. 2](<https://eprint.iacr.org/2019/279>)
- [Micciancio, Definition 10](<https://eprint.iacr.org/2024/1545>)
- [Question 0055](<https://aicr.info/c/0055/>)
- [Earlier research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/fd4b7d288faae1381162482f791202d71bbdb490/c/0054/pdf/proof.pdf>)
- [Earlier checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/fd4b7d288faae1381162482f791202d71bbdb490/c/0054/check.py>)
- [Hajiabadi and Kapron](<https://eprint.iacr.org/2017/146>)
