# A quadratic lower bound for polynomial reads in two-block riffle rank

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/b757cc72878498d25dacdee6566ac47742571c5e/solves/riffle-width-restrictions) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269009](https://doi.org/10.5281/zenodo.25269009) · [Download the proof ZIP](https://zenodo.org/records/25269009/files/riffle-width-restrictions-lean-v1.0.0.zip?download=1)

A two-block equality test shares a list of polynomial samples. Each use contributes a matrix of rank at most one. How short can the list be if the n requested coordinates are allowed to change?

Every choice of basis needs at least n(n+1)/2 polynomial reads over any field. The bound is exact over the rationals for even n and for n = 3. The paper proves the reduction in writing. Lean checks the dimension argument under explicit hypotheses and a six-read example.

Benjamin Rossman posed the identity problem. The proof uses classical binary apolarity. The supplementary notes credit the disjoint recovery proposal by tomatotomata, the interpolation method of Bini and the earlier proofs for unrestricted reads.

[Rossman, Appendix C](https://users.cs.duke.edu/~br148/riffle-rank.pdf) · [Binary apolarity, Section 2.5.3](https://arxiv.org/abs/1810.07679) · [Disjoint recoveries](https://github.com/open-goat/pequalnp-proofs/discussions/26249) · [Earlier interpolation result](https://github.com/sarveshkapre/discoveries/tree/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-interpolation) · [Separate all-field lower bound](https://github.com/sarveshkapre/discoveries/tree/b8dfbceb8910c1194aeacd20a2365a26d48769d7/solves/riffle-rank-lower-bound)

## Replay

Start with [the nine supplementary notes and their scope](CREDITS.md). The first script checks the rational example and the binary-form kernel calculation in small fields. The remaining programs check the extensions and comparison cases. Use Python 3.10 or newer with assertions enabled. The interpolation and 32-symbol papers linked above have their own separate proof packages.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v DecoderGrowth
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ExactDictionary
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v KernelWidth
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PencilRank
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ProjectionHierarchy
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v RationalSix
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v RiffleRank
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ThreeSymbols
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v WalshSupport
python3 -IB check_apolar.py
python3 -IB verify.py
python3 -IB check_dictionaries.py
python3 -IB check_limit.py
python3 -IB check_pencils.py
python3 -IB check_projection.py
python3 -IB check_three_blocks.py
python3 -IB check_walsh.py
python3 -IB check_capacity.py
```

## Authorship

Sarvesh Kapre used OpenAI Codex to develop the arguments, implement the checks, prepare the Lean proofs and write the paper. The proof and checker sources use the [Apache 2.0 license](LICENSE). See [credits and supplementary proofs](CREDITS.md). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
