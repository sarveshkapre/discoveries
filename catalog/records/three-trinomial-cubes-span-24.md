# A 27-root bound through normalized exponent span 24

Real algebraic geometry · 2026-11-29 · Computational result

**Question.** Can three cubed real trinomials attain 28 positive roots using exponents of normalized span at most 24?

**Result.** An exhaustive computation excludes 28 across the bounded range, counting multiplicities. Wider exponents remain open. The count uses all 645,325,076 unordered support triples in the stated search.

**Verification.** Documented.

**Method and credit.** Kapre first screened normalized spans through 21, covering 216,303,220 support triples. The later scan extended coverage to 24. NathanNT independently reproduced all 110,904 signed patterns in the span-24 scan with separate C++ and Python programs, testing all 512 sign choices directly.

## Sources

- [Original questions](<https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex>)
- [Public computation](<https://github.com/open-goat/pequalnp-proofs/discussions/27603#discussioncomment-20005460>)
- [NathanNT’s independent reproduction](<https://github.com/open-goat/pequalnp-proofs/discussions/27603#discussioncomment-20008107>)
- [Earlier span-21 computation](<https://github.com/open-goat/pequalnp-proofs/discussions/27603#discussioncomment-19993175>)
