# A cyclic pair coloring for every linear space on thirteen points

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/ab734e69f86c7f07f2a6d3963dc36871cec6a238/solves/efl-thirteen-points) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25649717](https://doi.org/10.5281/zenodo.25649717) · [Download the proof ZIP](https://zenodo.org/records/25649717/files/efl-thirteen-points.zip?download=1)

Every pairwise balanced design on thirteen points admits a numbering modulo thirteen such that each two-point block can be colored by the sum of its labels. The larger blocks can use the same thirteen colors without any repeated color at a point. This gives a computational proof of the thirteen-point case of Erdős–Faber–Lovász.

The program checked a coloring on all 8,764,098,353 design classes and balanced extension and deletion counts in 482 cells. A separate two-point extension calculation reproduced the labeled total. Twelve Lean modules verify the reduction, conditional transfer and a signed matching identity. The enumerations run outside Lean.

Kang, Kelly, Kühn, Methuku and Osthus proved the result at sufficiently large orders. Kirchweger, Peitl and Szeider covered orders through twelve and two ranges at thirteen. The construction uses McKay’s canonical construction path method. The number of classes agrees with Mousa’s simple rank-three matroid count after adding the single line.

[Erdős problem 19](https://www.erdosproblems.com/19) · [Large-order theorem](https://doi.org/10.4007/annals.2023.198.2.2) · [SAT 2023](https://doi.org/10.4230/LIPIcs.SAT.2023.13) · [3-uniform case](https://mathdiscoveries.org/results/erdos-faber-lovasz-small-n) · [McKay](https://doi.org/10.1006/jagm.1997.0898) · [Mousa](https://arxiv.org/abs/2612.14521) · [Labeled spaces](https://oeis.org/A056642)

## Replay

Start with [the results](results.json), [the cell counts](cells.csv) and the [support counts](support.csv). The quick Python checks need Python 3.10 or later and the standard library. The C++17 programs use Clang or GCC with 128-bit integer support. [WeightedCensus](WeightedCensus.lean) gives the final conditional statements. [SignedSupport](SignedSupport.lean) handles inclusion and exclusion in the two-point extension argument. The small C++ tests enumerate every labeled design through eight points and check deliberately invalid witnesses. The separate [point extension program](addpoints.cpp) needs no data files. Its columns are the order, isomorphism classes, labeled count and predicted labeled counts one and two orders ahead.

For the full census choose a fresh local directory named `out`. The prefix generates the 1,165,667 systems with eight large blocks. The remaining 512 parts are independent. Use `--jobs 3` to run three at once, `--shard 0` for a partial check, or `--resume` to verify completed files and continue. A full run can take hours. The [checksums](shards.sha256) use the basenames of `out/prefix.txt` and `out/shards/*.txt`. A full replay compares all 513 checksums and reproduces the tables. Colorings are reconstructed and checked during generation. The aggregate tests alone do not recheck the individual colorings. The coverage argument, including uniqueness of representatives, is in the paper.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v BlockCount
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CensusTransfer
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CliqueForm
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CoreReduction
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CyclicPalette
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FlagCoverage
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v LinkInvariant
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v MatchedPairs
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v OrbitWeight
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PairCompletion
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SignedSupport
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v WeightedCensus
python3 -IB audit42.py
python3 -IB malformed.py
c++ -O3 -std=c++17 tests.cpp -o tests
./tests
c++ -O3 -std=c++17 addpoints.cpp -o addpoints
./addpoints > observed.txt
cmp observed.txt addpoints.txt
c++ -O3 -std=c++17 design.cpp -o design
python3 -IB replay.py ./design out --jobs 3
python3 -IB audit42.py --replay out
```

## Authorship

Sarvesh Kapre is the author. The earlier study used AI assistance. OpenAI Codex developed the full enumeration, two-point extension calculation, checks and formalization and assisted with the argument and drafting. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
