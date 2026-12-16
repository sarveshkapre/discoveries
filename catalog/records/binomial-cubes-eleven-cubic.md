# Testing an eleven-power support

Algebra · 2026-12-15 · Equivalence

**Question.** Is there an exact criterion for one fixed support?

**Result.** One real nonzero root of a cubic must satisfy both private cube identities, the shared coefficient equation and all nonvanishing tests. These conditions suffice as well.

**Verification.** Written proof and checks. Finding separate roots for the three identities is insufficient. For rational exponents the isolated coefficient ratio has algebraic degree at most three.

**Method and credit.** Aargau proved the upper bound of nine. The order-seven polynomial, common-root bound and descent modulo five are due to maxkieff. NathanNT describes the earlier span-32 calculation and the two-cube interpolation method. The included span-64 census is the earlier Kapre release. Sarvesh Kapre used OpenAI Codex to develop and formalize the arguments, adapt prior proof code, implement and replay the calculations and draft the paper.

**In this archive.** [High multiplicity in sums of three cubed binomials](<../../solves/three-binomial-cube-multiplicities/>)

## Sources

- [Sparse root bounds](<https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex#L677>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/06f67a19fcbc297000868a381f9d7f13e80c6714/solves/three-binomial-cube-multiplicities/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/9d52a030239774a51b9f3aac0195b42f410a8d9e/solves/three-binomial-cube-multiplicities>)
- [maxkieff’s argument](<https://github.com/open-goat/pequalnp-proofs/discussions/21999#discussioncomment-19903895>)
- [Aargau’s bound](<https://github.com/open-goat/pequalnp-proofs/pull/23576>)
- [Earlier span-64 calculation](<https://github.com/sarveshkapre/pequalnp-proofs/tree/6623f56f248065441749a430db1da34eaeed3170/notes/sparse-cube-span-64>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269265>)
