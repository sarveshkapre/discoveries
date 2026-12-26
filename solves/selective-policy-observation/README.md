# The cost of sharing a completion across missing coordinates

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/1e70555aed7439a1f636525d63f080198c835028/solves/selective-policy-observation) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25657334](https://doi.org/10.5281/zenodo.25657334) · [Download the proof ZIP](https://zenodo.org/records/25657334/files/selective-policy-observation.zip?download=1)

A partially filled grid admits many ways to complete the entries. Charge a nonconstant line its length. How much extra cost can arise when every direction must use the same completion?

Four totals give the exact binary answer on any rectangle. For n rows and m columns, both at least two, the largest possible extra cost is nm if the dimensions have a common factor greater than one. Otherwise it is nm − 1. A separate comparison certifies 101 extra lookups across 166 finite grids.

The numerical grids derive from CedarBench and AutoCedar by Vatsa, Shome, Zhou and Eiers. See the Apache 2.0 notice. General hypergraph cuts follow Lawler and the treatment by Veldt, Benson and Kleinberg. The paper also discusses rough sets, realizability, support minimization and the classical partition problem.

[AutoCedar study](https://arxiv.org/abs/2607.03656) · [CedarBench](https://github.com/neselab/cedarbench/tree/26539202f02af19466002cecc3db42fbada40702) · [AutoCedar](https://github.com/neselab/cedar-synthesis-engine/tree/a0cf180977d799cf943514b67ffc260fc579b9a5) · [Lawler on cutsets](https://doi.org/10.1002/net.3230030306) · [Hypergraph cuts](https://arxiv.org/abs/2001.02817) · [Rough sets](https://doi.org/10.1007/BF01001956) · [Realizability](https://doi.org/10.1109/IRI.2019.00047)

## Replay

[RectangleCut](RectangleCut.lean) handles weighted binary tables and [SharpGrid](SharpGrid.lean) proves the exact maximum. [GridArchive](GridArchive.lean) checks the literal fiber lists. Python 3.10 or newer regenerates them from [the numeric inputs](grids.json), checks the archived counts for joint attainability and tests the formula on small tables. The benchmark extraction and comparison counts are inputs. The multi-color extension has a written proof. See [replay](replay.txt) and [attribution and changes](NOTICE.txt). The [Apache 2.0 terms](Apache-2.0.txt) cover the derived data.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v BlockCut
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridA
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridArchive
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridB
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridC
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridCut
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GridTotal
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Observation
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v RectangleCut
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Selective
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SharpGrid
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SizeCut
python3 -IB certify.py
python3 -IB rectangles.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex assisted with the constructions, proofs, formalization, enumeration and writing. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
