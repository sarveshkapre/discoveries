# Sharp limits for additive scores on permutation tests

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/ec5bf1dfa5ec8013667c57b51c023e84143590ee/solves/additive-assignment-benchmarks) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25649651](https://doi.org/10.5281/zenodo.25649651) · [Download the proof ZIP](https://zenodo.org/records/25649651/files/additive-assignment-benchmarks.zip?download=1)

One table gives a score for each query and label. Each permutation gets its own adjustment for every label, shared across all queries. We determine the sharp distributional bound for the number of correct answers and the information cost of selecting a table.

A single table attains the longest increasing subsequence bound at every threshold. Two tables attain the union bound through six labels. At seven, the optimum lies between 20,436 and 20,664 of 35,280. We also classify all balanced four-label panels and give exact small designs for incomplete pairwise comparisons.

Rhoades proved the dimension formula. Harremoës studied rate distortion on compact groups. Bristiel and Caputo proved the entropy inequality. The paper also cites earlier work on Latin squares, difference bases and local normalization. The examples use synthetic data.

[Rhoades on permutation statistics](https://doi.org/10.1017/fms.2024.75) · [Harremoës on rate distortion](https://doi.org/10.3390/e11020222) · [Bristiel and Caputo](https://arxiv.org/abs/2109.06009) · [Kemperman on uniqueness](https://msp.org/pjm/1991/148-2/pjm-v148-n2-p06-p.pdf) · [Latin critical sets](https://doi.org/10.3934/math.2021017) · [Banakh and Gavrylkiv](https://arxiv.org/abs/1704.02471)

## Replay

[PermutationLayers](PermutationLayers.lean) and [AtlasIncidence](AtlasIncidence.lean) prove the spanning bound by cancellation. [AdditiveCeiling](AdditiveCeiling.lean) and [SharpAssignment](SharpAssignment.lean) prove the upper tail, construction and exact rank. [SharedMaximum](SharedMaximum.lean) and [ShiftDesign](ShiftDesign.lean) prove the common maximum and the character obstruction from explicit hypotheses. The remaining reductions and applications use the written arguments in the paper. Run the finite checks in a clean copy with Python 3.10 or later and a C++17 compiler. [Checks](checks.json) includes the tables to reproduce. [Replay](replay.txt) records the verified declarations and hashes.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v AdditiveCeiling
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v AtlasIncidence
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PermutationLayers
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SharedMaximum
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SharpAssignment
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ShiftDesign
python3 -IB replay.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex assisted with derivations, searches, the Lean formalization, verification code and drafting. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
