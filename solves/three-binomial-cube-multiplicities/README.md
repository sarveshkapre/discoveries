# High multiplicity in sums of three cubed binomials

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/9d52a030239774a51b9f3aac0195b42f410a8d9e/solves/three-binomial-cube-multiplicities) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269265](https://doi.org/10.5281/zenodo.25269265) · [Download the proof ZIP](https://zenodo.org/records/25269265/files/three-binomial-cube-multiplicities-lean-v1.0.0.zip?download=1)

A sum of three cubed binomials can vanish to order seven at one positive root. I study what an order-eight example would require. In the five-exponent case only finitely many normalized shapes can work, and the span must exceed one million.

Lean proves that order eight or higher requires three nonzero input values with distinct normalized derivatives. Exact computations give the sharp bound seven through span 65. The general polynomial question remains open.

Aargau proved the upper bound of nine. The order-seven polynomial, common-root bound and descent modulo five are due to maxkieff. NathanNT describes the earlier span-32 calculation and the two-cube interpolation method. The included span-64 census is the earlier Kapre release.

[Sparse root bounds](https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex#L677) · [maxkieff’s argument](https://github.com/open-goat/pequalnp-proofs/discussions/21999#discussioncomment-19903895) · [Aargau’s bound](https://github.com/open-goat/pequalnp-proofs/pull/23576) · [Earlier span-64 calculation](https://github.com/sarveshkapre/pequalnp-proofs/tree/6623f56f248065441749a430db1da34eaeed3170/notes/sparse-cube-span-64)

## Replay

Start with [the proof guide](CREDITS.md) and [full reproduction commands](REPRODUCE.md). Eight Lean modules cover the nonvanishing and mean conditions and the earlier common-root result. The finite and algebraic parts have separate proofs and programs. The short checks below use Python 3.11 or newer, PARI/GP 2.17.4 and a C++17 compiler. The final command checks the million-height count from the saved masks. The full instructions regenerate those masks from the original moment equations and run the independent counter in both directions.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v BinomialOrder
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CommonDescent
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CommonMoments
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CommonRoot
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CubeMoments
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v EqualMean
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v NecessaryEight
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SingleInput
python3 -IB originals/one-vanishing-cube/check_moments.py
python3 -IB recount_height.py
python3 -IB check_height_exceptions.py
python3 -IB ratio_mask.py originals/eleven/verification.txt 1000000
```

## Authorship

Sarvesh Kapre used OpenAI Codex to develop and formalize the arguments, adapt prior proof code, implement and replay the calculations and draft the paper. The code uses the [Apache 2.0 license](LICENSE). See [credits and changes](CREDITS.md). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
