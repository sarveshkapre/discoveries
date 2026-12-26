# Seven observed cycles admit a small circuit completion

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/fe1ec8a2b620e5648e868ab74191194ffbda2d65/solves/matching-block-completions) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25649745](https://doi.org/10.5281/zenodo.25649745) · [Download the proof ZIP](https://zenodo.org/records/25649745/files/matching-block-completions.zip?download=1)

Each shore of a bipartite graph has eight groups of m points. Five perfect matchings leave each row group. In the cyclic family, any prescribed blocks of cycle rank at most seven admit a completion using at most 36m − 1 binary monotone gates when exactly one row and one column are selected.

Four Lean modules check the exchange argument, the conditional filter, reachability and fibre assembly. Two C++ connectivity tests give the same 13 passes. The circuit library and its exhaustive truth tables are checked outside Lean.

pjscruggs proposed the family, threshold and tree alignment. Jonathan McCaffrey described compilation by sheet. The mixed cuts adapt JunhongLimQ’s circuits and partner wire. The extension uses seven oriented inputs and changes the forest to find a usable circuit.

[Degree-five problem](https://github.com/open-goat/pequalnp-proofs/discussions/33154)

## Replay

[CyclePivot](CyclePivot.lean) changes the coordinates of a binary cycle space. [ExchangeFilter](ExchangeFilter.lean) and [CutParity](CutParity.lean) prove that an empty terminal family implies a covered choice under explicit hypotheses. [FibreAssembly](FibreAssembly.lean) combines local outputs on valid inputs. The paper supplies the graph interpretation. The C++17 programs use Clang or GCC. Redirect the generator and verifier output exactly as shown. The three additional gate lists are part of the proof. The two elimination runs should agree line for line. The optional Python 3 test on Unix checks the verifier on malformed and incorrect circuits. Node.js reproduces the separate two-cycle examples in [replay.json](replay.json).

Use Lean 4.36.0. The Lean files depend only on the standard library. The package builds without Mathlib. The commands below reproduce the build, separate kernel checks and computations.

```sh
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CutParity
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CyclePivot
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ExchangeFilter
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FibreAssembly
c++ -std=c++17 -O3 templates.cpp -o templates
c++ -std=c++17 -O3 truth.cpp -o truth
c++ -std=c++17 -O3 eliminate.cpp -o eliminate
./templates > witnesses.txt
./truth witnesses.txt exceptions.txt > covered.txt
./eliminate < covered.txt
c++ -std=c++17 -O3 -DSIMPLE_BFS eliminate.cpp -o bfs
./bfs < covered.txt
python3 -IB negative.py
node check.cjs
```

## Authorship

Sarvesh Kapre is the author. OpenAI ChatGPT and OpenAI Codex assisted the initial study. OpenAI Codex developed the seven-cycle extension, wrote the code and Lean proofs and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
