# Return barriers for the earlier-pair-counting sequence

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/28240ec64e97015e7dadc5e7e13333ef65f54c32/solves/pair-count-growth) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268901](https://doi.org/10.5281/zenodo.25268901) · [Download the proof ZIP](https://zenodo.org/records/25268901/files/pair-count-growth-lean-v1.0.0.zip?download=1)

A term counts pairs of distinct earlier positions whose values sum to its predecessor. A fixed prefix gives a lower bound on the output at any new occurrence of a value. A descending scan finds the greatest lower endpoint of an interval preserved by that test until the sequence exits at the top.

Any future return below 15,667 requires an earlier value of at least 141,395,782. Before either 5 or 9 can occur, a term must reach at least 141,444,400. Lean proves the general results and the 32-term starting check. C++ checks 100 million terms, the two intervals and their endpoints. Infinite avoidance remains open.

Joshua B. Weinstein proposed the sequence. Thomas Scheuerle gave the generating function and Sean A. Irvine tabulated a million terms. The Open Math Agents argument by aleksandralekseev78140-star with Arena Agent Mode already uses eight old pairs and the number of distinct values. This study optimizes the interval, retains multiplicities and checks a finite chain of 32 checkpoints. The paper also credits max-otc and SebasBlackburn for the statement and an earlier finite split.

[OEIS A399995](https://oeis.org/A399995) · [Earlier record-height reduction](https://github.com/lefttosolve2/open-math-agents/pull/122828) · [Problem statement](https://github.com/lefttosolve2/open-math-agents/pull/66504) · [Earlier finite split](https://github.com/lefttosolve2/open-math-agents/pull/175003) · [MathWorld](https://mathworld.wolfram.com/Earlier-Pair-CountingSequence.html)

## Replay

Use Python 3 with assertions enabled and a C++17 compiler. Run in a fresh working copy. The small runs use 40,000 terms. The full run creates a 400 MB binary file, uses several GB of working memory and may take some time. The stream contains little-endian unsigned 32-bit terms. Its SHA-256 is recorded in [replay.txt](replay.txt). The [32 checkpoints](steps.csv) use the independent [prefix logs](checkpoints.txt) for the intermediate sizes. To regenerate each of those logs, for a prefix of N terms pipe the first 4N bytes of `terms.bin` into `./verify`. Concatenate in the order of [checkpoints.txt](checkpoints.txt). The first eight rows use direct pair enumeration. To repeat the optional table comparison, give `python3 -IB compare.py terms.bin a399995_1.txt.gz` a local copy of [Irvine’s table](https://oeis.org/A399995/a399995_1.txt.gz).

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PairCrossing
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PairGuards
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PairHistory
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PairScan
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PairSeed
c++ -std=c++17 -O3 baseline.cpp -o baseline
./baseline
c++ -std=c++17 -O3 online.cpp -o online
c++ -std=c++17 -O3 verify.cpp -o verify
c++ -std=c++17 -O3 support.cpp -o support
./online --test
./online 40000 16 | ./verify
./online 100000000 8192 > terms.bin
./verify --bands < terms.bin > computed.txt
cmp computed.txt final.txt
./support < terms.bin
python3 -IB steps.py terms.bin checkpoints.txt computed.txt > computed.csv
cmp computed.csv steps.csv
```

## Authorship

Sarvesh Kapre is the author. OpenAI Codex assisted with the mathematics, programming, Lean formalization, checks and writing. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
