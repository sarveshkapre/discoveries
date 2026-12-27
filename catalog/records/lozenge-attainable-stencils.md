# Two failures with a placement on every board

Enumerative combinatorics · 2026-12-13 · Counterexample

**Question.** Do the fixed-column identities hold if every sampled board has room for the specified number of lozenges?

**Result.** For 15 lozenges the order-30 backward difference at side 37 is 1 modulo 3. The order-31 difference at side 38 is 2 modulo 3. Both predictions are divisible by 3, even though every side from 7 to 38 supports a matching of size 15.

**Verification.** Lean with 6 native checks. Six fixed counts use native_decide. Two integer calculations reproduce the residues.

**Related literature.** In Cole Dexter’s November 29 paper, Eq. (1) leaves only the last power sum in the discrepancy. Substituting r + 1 in Lemma 3.1 gives Uᵣ₊₁ = 2ʳ binom(r + 1, 2). Kapre’s proof counts collisions directly and checks two finite differences at k = 15. [Literature review](<../../PRIORITY.md#lozenge-attainable-stencils>) · [OEIS A273464](<https://oeis.org/A273464>) · [Dexter, Eq. (1) and Lemma 3.1](<https://www.alphaxiv.org/abs/2611.triangular-honeycomb-matchings>) · [Archived PDF](<https://doi.org/10.5281/zenodo.25615547>) · [NOELOO6](<https://github.com/lefttosolve2/open-math-agents/pull/45443>) · [Threshold discussion](<https://github.com/lefttosolve2/open-math-agents/issues/236518#issuecomment-7547552317>)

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
