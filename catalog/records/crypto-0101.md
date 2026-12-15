# A proposed overhead bound for single-output obfuscation

Obfuscation · 2026-12-13 · Proposed bound

**Question.** Can a single-output obfuscator meeting the security and correctness conditions in c/0101 use arbitrarily small linear overhead?

**Result.** Assuming NP ⊈ BPP, the note proposes ruling out a uniform bound of (1 + ε)s + λᶜ gates for some ε > 0 and every fixed c > 0. It uses a proposed vertex-cover recovery algorithm on subdivided graphs.

**Verification.** Public fork · finite checks only. The corrected checker passed 529 subdivision cases and 313 De Morgan rewrites. These examples do not verify the general extraction or security argument. The equal-size moves and infinitely-often implications await review. Ordinary truth-table MCSP remains open.

**Method and credit.** OpenGoat / PEqualNP supplied the circuit bound and local moves. The witness argument is due to Lu, Mazor, Oliveira and Pass. OpenAI Codex developed the algorithmic adaptation and reduction under Sarvesh Kapre’s direction.

## Sources

- [Original question](<https://aicr.info/c/0101/>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/9b64cb7e6f0b1b7defa780c4bc2716ace219434d/c/0101/pdf/proof.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/9b64cb7e6f0b1b7defa780c4bc2716ace219434d/c/0101/check.py>)
- [Source](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/9b64cb7e6f0b1b7defa780c4bc2716ace219434d/c/0101/latex/proof.tex>)
- [OpenGoat / PEqualNP, §5](<https://pequalnp.com/papers/note-1.pdf>)
- [Lu, Mazor, Oliveira and Pass](<https://eprint.iacr.org/2024/1524>)
