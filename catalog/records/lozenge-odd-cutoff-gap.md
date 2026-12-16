# The exact error one side before the odd-column cutoff

Enumerative combinatorics · 2026-12-13 · Written theorem

**Question.** By how much does the eventual polynomial for k = 2r + 1 lozenges overcount at side r?

**Result.** For r ≥ 1 the difference P₂ᵣ₊₁(r) − T(r, 2r + 1) equals 2ʳ binom(r + 1, 2). The first four discrepancies are 2, 12, 48 and 160.

**Verification.** Proof on paper. The proof counts three paths from a degree-three center. The per-class weight is two. The general calculation is independent of the formalized finite examples.

**Method and credit.** Petros Hadjicostas proposed the identities. NOELOO6 gave an earlier example at k = 3 and proved eventual polynomiality. In a December 9 comment, ckpxgfnksd-max established the cutoff and its sharpness for odd columns. This paper counts the discrepancy and tests two differences in which every board admits a placement. Sarvesh Kapre directed the study. OpenAI Codex assisted with the argument, wrote the formal proofs and checking code, and drafted the manuscript.

**In this archive.** [The exact gap in odd columns of triangular lozenge counts](<../../solves/fixed-lozenge-differences/>)

## Sources

- [Original question](<https://oeis.org/A273464>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/eb83e46b4e1d7c0435f4c13a8acae8a8b6c26230/solves/fixed-lozenge-differences/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/f005afd84eb8b4e39447fd577030202c03e744bb/solves/fixed-lozenge-differences>)
- [Source paper](<https://arxiv.org/abs/1909.06336>)
- [Earlier counterexamples and eventual polynomiality](<https://github.com/lefttosolve2/open-math-agents/pull/45443>)
- [Prior method](<https://github.com/lefttosolve2/open-math-agents/issues/236518#issuecomment-7547552317>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25227338>)
