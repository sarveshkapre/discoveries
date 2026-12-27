# The exact gap in odd columns of triangular lozenge counts

**Literature update.** In Cole Dexter’s November 29 paper, Eq. (1) leaves only the last power sum in the discrepancy. Substituting r + 1 in Lemma 3.1 gives Uᵣ₊₁ = 2ʳ binom(r + 1, 2). Kapre’s proof counts collisions directly and checks two finite differences at k = 15. [Comparison and sources](../../PRIORITY.md#lozenge-attainable-stencils)

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/f005afd84eb8b4e39447fd577030202c03e744bb/solves/fixed-lozenge-differences) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25227338](https://doi.org/10.5281/zenodo.25227338) · [Download the proof ZIP](https://zenodo.org/records/25227338/files/fixed-lozenge-differences-lean-v1.0.0.zip?download=1)

For k = 2r + 1 lozenges with r ≥ 1, the polynomial for large triangular boards overcounts the tilings at side r by exactly 2ʳ binom(r + 1, 2). At k = 15 every board in two failing finite differences admits a tiling.

Lean checks two finite failures at 15 lozenges. Six counts use native_decide and rely on the compiler. Two integer calculations agree on both residues. The general gap formula has a written proof.

Petros Hadjicostas proposed the identities. NOELOO6 gave an earlier example at k = 3 and proved eventual polynomiality. In a December 9 comment, ckpxgfnksd-max established the cutoff and its sharpness for odd columns. This paper counts the discrepancy and tests two differences in which every board admits a placement.

[Original question](https://oeis.org/A273464) · [Source paper](https://arxiv.org/abs/1909.06336) · [Earlier counterexamples and eventual polynomiality](https://github.com/lefttosolve2/open-math-agents/pull/45443) · [Prior method](https://github.com/lefttosolve2/open-math-agents/issues/236518#issuecomment-7547552317)

## Replay

`NativeStencils.lean` combines the order-30 and order-31 statements. Inspect `TwoCounts.lean` and `BothStencils.lean` for the reductions with explicit numerical hypotheses. Their dependencies are `propext`, `Classical.choice` and `Quot.sound`. The combined theorem also depends on the six native evaluations displayed in `replay.txt`. Kernel replay preserves these dependencies.

`verify.py` uses weighted matchings on a rotation quotient. `attainable_rotation.py` uses independent sets in an orbit conflict graph. `rotation.py` checks the comparison at nine lozenges. `gap_check.py` uses the unquotiented graph to evaluate four small odd columns and an additional difference within the polynomial range. Run these scripts from the package directory without Python optimization.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v AttainableArithmetic
lake env leanchecker -v AttainableCounting
lake env leanchecker -v AttainableSide10
lake env leanchecker -v AttainableSide7
lake env leanchecker -v BothStencils
lake env leanchecker -v Counting
lake env leanchecker -v EvenArithmetic
lake env leanchecker -v FastCount
lake env leanchecker -v Fixed11
lake env leanchecker -v Fixed34
lake env leanchecker -v Fixed35
lake env leanchecker -v Fixed37
lake env leanchecker -v Fixed38
lake env leanchecker -v Fixed8
lake env leanchecker -v Geometry
lake env leanchecker -v NativeStencils
lake env leanchecker -v Orbits
lake env leanchecker -v PackedCertificate
lake env leanchecker -v PackedCount
lake env leanchecker -v TwoCounts
python3 -IB verify.py
python3 -IB rotation.py
python3 -EsB attainable_rotation.py
python3 -EsB gap_check.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex assisted with the argument, wrote the formal proofs and checking code, and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
