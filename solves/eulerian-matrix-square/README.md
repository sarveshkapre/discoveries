# Strict interlacing through row 1024 of the squared Eulerian triangle

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/f250ae6ac694154a260a138145d77f64c2fc1399/solves/eulerian-matrix-square) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268662](https://doi.org/10.5281/zenodo.25268662) · [Download the proof ZIP](https://zenodo.org/records/25268662/files/eulerian-matrix-square-lean-v1.0.0.zip?download=1)

After removing the common factor x, the row polynomials of the ordinary square of the Eulerian triangle have simple negative roots and strictly interlace through row 1,024. A separate proof shows that the midpoint required by Lemma 8.1(2) of Qihang Xie’s December revision does not exist at row 352.

Two integer programs certify 522,753 intervals. The second verifier checks 2,093,060 signs, including both endpoints of each interval and the two outside signs of each row. The midpoint result concerns the argument for all rows. It gives no counterexample to real-rootedness or interlacing.

Mao and Wang posed the real-rootedness question. Qihang Xie reported interlacing through 300 in the December revision and proposed an all-orders proof of real-rootedness. Chengyi Fang separately treated products of weighted Delannoy triangles.

[The Narayana transformation](https://arxiv.org/abs/2607.01572v1) · [Xie’s November version](https://doi.org/10.5281/zenodo.24630779) · [Xie’s December revision, Lemma 8.1](https://aixiv.online/pdf/2612.03519v2#page=17) · [Fang’s separate Delannoy result](https://hexagonmath.org/2611.01343v1)

## Replay

Use Python 3 with assertions enabled, a C++17 compiler, 64-bit unsigned long and GMP with C++ bindings. Add GMP’s include and library paths if needed. The generator rebuilds the table from the Eulerian recurrence. The verifier uses inclusion-exclusion, different scaling and a different sign routine. The SHA-256 of the complete generated table is in [replay.txt](replay.txt). Only rows 352 and 1024 are stored here. [versions.txt](versions.txt) identifies the two source versions. Four Lean modules check the missing midpoint, including the estimates for the logarithms and the unrestricted discrete maximum. The other three verify the implication from brackets to interlacing, the rounding bounds and the obstruction to simultaneous ties and zeros in the earlier prescription. The integer sign table is computed outside Lean. Run from this directory.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v AlternatingGaps
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v HornerEnclosure
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v MissingMidpoint
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SeamLogs
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SeamWeight
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v TieExclusion
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v UniquePair
c++ -std=c++17 -O3 interlace.cpp -lgmpxx -lgmp -o interlace
c++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all verify.cpp -lgmpxx -lgmp -o verify
./interlace 1024 table > separators.dat 2> observed.txt
cmp generator.txt observed.txt
shasum -a 256 separators.dat
awk '$1==352 || $1==1024' separators.dat | cmp samples.txt -
./verify 1024 < separators.dat > checked.txt
cmp verifier.txt checked.txt
./interlace 100 table | python3 -IB negative.py > rejected.txt
cmp negative.txt rejected.txt
python3 -IB check_eulerian_square.py 100 > earlier.txt
cmp through100.txt earlier.txt
```

## Authorship

Sarvesh Kapre is the author. OpenAI Codex assisted with the mathematical arguments, literature comparison, implementation, verification, formalization and writing. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
