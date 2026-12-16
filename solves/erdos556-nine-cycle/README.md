# Odd cycles through one more vertex in a recursive coloring

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/d105e4ce35efa219195614c2d6af785ff474bbf5/solves/erdos556-nine-cycle) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268396](https://doi.org/10.5281/zenodo.25268396) · [Download the proof ZIP](https://zenodo.org/records/25268396/files/erdos556-nine-cycle-lean-v1.0.0.zip?download=1)

Extend the recursive k-color construction with blocks of even size m ≥ 6 by one vertex. After d ≤ m − 2 arbitrary edge deletions, at least binom(m − d, 2) · (m − 2)! monochromatic cycles of length m + 1 pass through the new vertex. The minimum is exact. We classify the corresponding clique deletion sets and give local versions of the bound.

With four blocks of eight, exactly 826,524 labeled extensions attain the minimum of 20,160 nine-cycles. Separately, the Toeplitz threshold is 2^(k − 1)(L − 1) + 1 for odd L ≥ 2^k + 1. The paper gives the graph proofs. Eight Lean modules check components and the explicit nine-cycle certificate. The unrestricted three-color problem at length nine remains open.

The Erdős Problem a Day report gives the four-difference certificate at length nine. The interval argument generalizes that construction. Jenssen and Skokan treat sufficiently long odd cycles. Huang, Lu, Yang and Chen study unrestricted multiplicities in two colors.

[Erdős problem 556](https://www.erdosproblems.com/556) · [Earlier four-difference argument](https://erdosproblemaday.com/report/556) · [Jenssen and Skokan](https://arxiv.org/abs/1608.05705) · [Huang, Lu, Yang and Chen](https://arxiv.org/abs/2609.07285) · [Small Ramsey Numbers](https://www.combinatorics.org/ojs/index.php/eljc/article/viewFile/DS1/pdf)

## Replay

Use Python 3.9 or later with assertions enabled and a C++17 compiler. The Lean modules check the polynomial inequalities in the Hamilton count, split counts and coverage estimates, abstract descent, neighbor selection, the bounds for the difference construction and an explicit cycle in every three-coloring constant on the four specified differences. The graph arguments are written proofs. The C++ table [deletions.txt](deletions.txt) lists m, the number d missing, the number of sets tested, the minimum number of Hamilton cycles and the number of minimizing deletion sets. The [extension counts](extensions.txt) use multinomial weights on 45⁴ profiles. The [historical checks](historical.txt) use the recovered clause and coloring files. Run from this directory.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v BlockDescent
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v DyadicRails
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v HamiltonLoss
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v NineRings
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PathCoverage
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SplitFactorials
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SplitNeighbors
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v StrictDeletion
python3 -IB profiles.py > observed.txt
cmp observed.txt extensions.txt
c++ -std=c++17 -O3 hamilton.cpp -o hamilton
./hamilton > direct.txt
cmp direct.txt deletions.txt
python3 -B originals/verification/check_erdos556.py > old.txt
python3 -B originals/verification/check_partitions.py >> old.txt
cmp old.txt historical.txt
```

## Authorship

Sarvesh Kapre is the author. OpenAI Codex assisted with the arguments, formalization, verification code, literature checks and writing. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
