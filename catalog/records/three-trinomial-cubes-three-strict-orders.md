# Three exponent orderings with at most 27 positive roots

Real algebraic geometry · 2026-12-05 · Partial result

**Question.** For which exponent orderings does the span-24 bound persist when the gaps between exponents can grow arbitrarily?

**Result.** A nonzero sum of three cubed real trinomials has at most 27 positive roots, counted with multiplicity, whenever its 30 labeled expanded powers have the same strict order as one of the three representatives listed in the proof package. There is no span restriction within those orders. The global bound is 28, and attainability is open.

**Verification.** Public argument and exact arithmetic replay.

**Method and credit.** Kapre posted the three proofs in response to NathanNT’s question. Each proof combines two inequalities obtained by Rolle’s theorem and proves a strict inequality in the exponent gaps. The Python and PARI/GP checkers verify the polynomial comparisons. NathanNT independently reproduced the earlier finite scan.

**In this archive.** [Positive roots of sums of three trinomial cubes](<../../solves/three-trinomial-cubes/>)

## Sources

- [Original questions](<https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex>)
- [Published proof and checker](<https://github.com/open-goat/pequalnp-proofs/discussions/27603#discussioncomment-20156881>)
