# A proposed overhead bound for single-output obfuscation

Obfuscation · 2026-12-15 · Proposed bound

**Question.** Can single-output obfuscation achieve arbitrarily small linear overhead under the conditions of c/0101?

**Result.** Assuming NP ⊈ BPP, the note proposes ruling out a uniform bound of (1 + ε)s + λᶜ gates for some ε > 0 and every fixed c > 0 by recovering a vertex cover on subdivided graphs.

**Verification.** Under review. Lean covers one guarded circuit rewrite. The recovery argument, witness maps and security implications await review. Ordinary truth-table MCSP remains open.

**Method and credit.** OpenGoat / PEqualNP supplied the circuit bound and local moves. The witness argument is due to Lu, Mazor, Oliveira and Pass. OpenAI Codex developed the algorithmic adaptation and reduction under Sarvesh Kapre’s direction.

## Sources

- [Original question](<https://aicr.info/c/0101/>)
- [GitHub PR #322](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/322>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/e9a63ea80809331af1fbbf430cbb6255e0de8c77/c/0101/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/e9a63ea80809331af1fbbf430cbb6255e0de8c77/c/0101/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/e9a63ea80809331af1fbbf430cbb6255e0de8c77/c/0101/latex/proof.tex>)
- [Lean · Frontier.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/e9a63ea80809331af1fbbf430cbb6255e0de8c77/c/0101/lean/Frontier.lean>)
- [OpenGoat’s edge-function proof](<https://opengoat.com/papers/note-1>)
- [Lu–Mazor–Oliveira–Pass witness argument](<https://eprint.iacr.org/2024/1524>)
- [Earlier research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/9b64cb7e6f0b1b7defa780c4bc2716ace219434d/c/0101/pdf/proof.pdf>)
- [Earlier checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/9b64cb7e6f0b1b7defa780c4bc2716ace219434d/c/0101/check.py>)
- [Earlier source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/9b64cb7e6f0b1b7defa780c4bc2716ace219434d/c/0101/latex/proof.tex>)
- [OpenGoat / PEqualNP, §5](<https://pequalnp.com/papers/note-1.pdf>)
