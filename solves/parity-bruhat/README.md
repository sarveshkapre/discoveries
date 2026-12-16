# Simultaneous Bruhat comparisons by inserting large letters

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/73e547af3f2ff02111a1b23e968a9b1ea9e4a8a5/solves/parity-bruhat) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268903](https://doi.org/10.5281/zenodo.25268903) · [Download the proof ZIP](https://zenodo.org/records/25268903/files/parity-bruhat-lean-v1.0.0.zip?download=1)

Fix a permutation of m letters at each vertex of a finite partial order. Insert the same k new largest letters into each word, preserving its old order. How small can k be if all required Bruhat comparisons must hold at once?

For m ≥ 3 and a longest chain of L ≥ 1 steps, the sharp worst case is L(m − 2) + 1. At m = 2 it is the ceiling of L/2. For a given assignment, the solver returns earliest placements and a sequence of rank inequalities witnessing optimality. Four Lean modules check key implications.

The paired insertion was motivated by Pan, Skandera and Wang. They proved the all-size comparison for their own bijection in Theorem 8.17. The simultaneous insertion question allows arbitrary words. There is no priority claim for the earlier conjecture.

[Pan, Skandera and Wang](https://arxiv.org/abs/2606.13162) · [Tableau criterion](https://doi.org/10.37236/1246) · [Pan, Skandera and Wang, Theorem 8.17](https://arxiv.org/abs/2610.04809v2) · [Separate formal treatment](https://www.trureturing.org/research/psw-bruhat-increasing-bijection/)

## Replay

Run Python 3.10 or newer with assertions enabled. The [solver](schedules.py) prints an optimal schedule for the four-word example. The [checker](verify_schedules.py) compares explicit tableaux, validates lower-bound paths and tests all sizes 1 through 7 for worst-case chain lengths up to 16 by dynamic programming. The [cut histograms](through20.csv) use arbitrary-precision multiplicities. States are counted over all value cuts, including the two trivial ones. Tight coordinates and total margin use only the proper positive prefix and value cuts. The [historical table](exhaustive_table.csv) and four old receipts describe earlier runs. Their underlying shard files are unavailable. The new weighted calculation is self-contained and uses none of those receipts.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PairBoundary
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v RankSchedule
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v RankSlack
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SharpChains
python3 -IB schedules.py
python3 -IB verify_schedules.py > new-checks.txt
cmp checks.txt new-checks.txt
python3 -IB check.py
python3 -IB masks.py > new-counts.csv
cmp through20.csv new-counts.csv
```

## Authorship

Sarvesh Kapre used OpenAI Codex to develop and test the arguments, write the solver and Lean proofs, and draft the paper. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
