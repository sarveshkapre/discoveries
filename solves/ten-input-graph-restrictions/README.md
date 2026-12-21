# Exact circuit sizes on every restriction of three graph functions

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/d7b272a1343b091a56d3b7857a3e973de2f1a286/solves/ten-input-graph-restrictions) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269261](https://doi.org/10.5281/zenodo.25269261) · [Download the proof ZIP](https://zenodo.org/records/25269261/files/ten-input-graph-restrictions-lean-v1.0.0.zip?download=1)

Select vertices of a graph and ask whether both ends of an edge are selected. For three ten-vertex graphs I determine the exact circuit size after any partial assignment. One formula covers all 177,147 cases.

Fixing one or more inputs leaves maxima of 14, 15 and 15 gates. Lean certifies 446 restricted lower bounds and a further nine-vertex calculation. A Python verifier checks the reductions to 168 graphs.

Henri-Mertens proved the full 17-gate bounds for 136220 and 136418. Sheep12358 proved 136358. The restricted analysis uses their work, an auxiliary bound by tmuniz1901-code and the search methods credited in the package.

[Edge functions and vertex covers](https://opengoat.com/papers/note-1) · [Henri-Mertens on 136220](https://github.com/open-goat/pequalnp-proofs/pull/177985) · [Sheep12358 on 136358](https://github.com/open-goat/pequalnp-proofs/pull/180038) · [Henri-Mertens on 136418](https://github.com/open-goat/pequalnp-proofs/pull/172323) · [Auxiliary result by tmuniz1901-code](https://github.com/open-goat/pequalnp-proofs/pull/16459)

## Replay

The two unrestricted results for 136220 and 136358 are cited separately. Every proper restriction is covered without using those two citations. The first two scripts identify the original graphs and selected samples. The last two check the formulas and all partial assignments. They require Python 3.10 or newer with assertions enabled. The final proof uses the written reduction rules, with Lean and Python checking separate parts. Large kernel decisions can take several minutes. Use LEAN_NUM_THREADS=1 on a memory-limited machine.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v AllCases
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Archive136418
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Archive8401
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Audit
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Conditional
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CoreTransfer
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Engine
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FaceBridge
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Faces16a64
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GateProof
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GraphDefinitions
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GraphEngine
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GraphFaces
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v LastFace
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v NineBound
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v NineEngine
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v NineFaces
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v NineHigh
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v NineOne
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v NineZero
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Restricted
python3 -IB check.py
python3 -IB check_neighbors.py
python3 -IB covers.py
python3 -IB all_graphs.py
```

## Authorship

Sarvesh Kapre used OpenAI Codex to develop the restriction arguments, adapt the Lean proofs, check the calculations and write the paper. The code and adapted proof sources retain the [Apache 2.0 license](LICENSE). See [attribution and changes](CREDITS.md). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
