# Sharp cutoffs for decimal doubling without equal adjacent digits

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/f2d2cf92ab37fbe6e47fa9127a4d9b8037cb1f9c/solves/decimal-doubling-cores) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268189](https://doi.org/10.5281/zenodo.25268189) · [Download the proof ZIP](https://zenodo.org/records/25268189/files/decimal-doubling-cores-lean-v1.0.0.zip?download=1)

How many times can you double a repeating decimal before the first equal neighbors appear? Starting with clean digits, surviving 37 doublings guarantees that they will never appear. For decimals allowed an initial nonrepeating part, the cutoff is 68.

There are 1,048 permanent cyclic survivors in 28 orbits under doubling and rotation. For one-sided expansions, 132,578 points survive. Twelve Lean modules verify the cyclic theorem, both sharp examples, the rational tail reduction and the recurrences. Python and C++ independently check the one-sided count and upper bound.

The motivation comes from Sloane’s A323830 and A323831. PianothShaveck supplied the Lean convergence proof for the ordinary deletion process in the A323831 formulation. Sunidhiashtekar submitted the transfer to A323830. The cutoffs concern the first equal pair before any deletion.

[OEIS A323830](https://oeis.org/A323830) · [OEIS A323831](https://oeis.org/A323831) · [Furstenberg’s theorem](https://math.ucsd.edu/~asalehig/F_Disjointness.pdf) · [trnorga’s statement](https://github.com/lefttosolve2/open-math-agents/pull/51108) · [hafidh561’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/184566) · [PianothShaveck’s proof](https://github.com/lefttosolve2/open-math-agents/pull/139983) · [Transfer by sunidhiashtekar](https://github.com/lefttosolve2/open-math-agents/pull/220692)

## Replay

Use Python 3 with assertions enabled and a C++17 compiler supporting unsigned 128-bit integers. [CyclicDecimal.lean](CyclicDecimal.lean) proves the 37-step cutoff. [CyclicCounts.lean](CyclicCounts.lean) certifies the [orbit table](orbits.csv). The decimal blocks in its last column are strings with significant leading zeros. [TailTransfer.lean](TailTransfer.lean) proves the reduction for rationals, the recurrences and the lower bound of 68. The argument for real inputs is in the paper. The two one-sided enumerations compare the complete ordered list of preperiod, denominator, numerator and first failure. The value −1 denotes permanent survival. Run in a fresh directory. The last three scripts concern the separate integer experiments. The first of those reports the maximum across both cohorts.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CyclicCounts
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CyclicDecimal
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridClass
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridCollect
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridKernel
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridLayers
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridList
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridMiddle
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridOrbit
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridShifts
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridWindow
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v TailTransfer
python3 -IB classify.py
c++ -std=c++17 -O3 refine.cpp -o refine
./refine
./refine --cells | python3 -IB classify.py --cells
python3 -B tails.py
python3 -B tails.py --rows > python.csv
c++ -std=c++17 -O3 suffix.cpp -o suffix
./suffix > direct.csv
cmp python.csv direct.csv
python3 -IB periodic_search.py
python3 -IB check.py
python3 -B endpoints.py
```

## Authorship

Sarvesh Kapre used ChatGPT and OpenAI Codex to develop the arguments, write and check the programs and Lean proofs, and draft and revise the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
