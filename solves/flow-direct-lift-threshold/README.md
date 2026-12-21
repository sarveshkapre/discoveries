# Sharp length thresholds for lifting modular flow steps

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/2cd6b0deedbf6feb90803b14f62f8ab0ca7b8957/solves/flow-direct-lift-threshold) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268666](https://doi.org/10.5281/zenodo.25268666) · [Download the proof ZIP](https://zenodo.org/records/25268666/files/flow-direct-lift-threshold-lean-v1.0.0.zip?download=1)

For a nonzero modular flow step of increment c on a cycle C, impose lower bounds t and s on the edge cuts of G and G minus the edges of C. For 3 ≤ c ≤ k − 3 the shortest step without adjacent integer representatives has length 2A(c) + 2A(k − c), where A(j) is the larger of ⌈(k + s)/(j − 2)⌉ and ⌈(k + t)/j⌉. Simple bipartite graphs attain the bound with C induced. With both requirements zero, simple planar cubic graphs also attain it.

At modulus seven and increment three the threshold rises from 22 to 32 when every cut has at least 20 edges, then to 38 if every cut must retain five edges outside the cycle. The obstruction concerns direct adjacency. No claim of disconnectedness follows.

Dave Goel proved the ordinary lower bound, the lifting criterion and the direct lifts for increments of magnitude one and two. The examples attain that bound. The paper also accounts for two connectivity requirements.

[Goel’s lower bound, inequality (5)](https://hexagonmath.org/pdf/2611.00521v1#page=9) · [Esperet et al., Problem 2.6](https://arxiv.org/pdf/2512.17342v4#page=6) · [Goel’s cut criterion and bound](https://hexagonmath.org/2611.00521v1) · [Goel’s uniform connectivity results](https://hexagonmath.org/2611.01084v2)

## Replay

Use Python 3.9 or later with assertions enabled. [Attainment](Attainment.lean) shows sharpness for the abstract cut data. [TwoCuts](TwoCuts.lean) rules out simultaneous integer balance for every possible increment. [BipartiteFill](BipartiteFill.lean) and [PlanarBlocks](PlanarBlocks.lean) prove the column and partition lemmas. The circulation criterion, graph constructions and planarity proof are in the paper. The first two commands verify the new constructions. The last four replay the original chord, subdivision and small-graph checks.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Attainment
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v BipartiteFill
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CutCharge
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CutThreshold
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v LiftSigns
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PlanarBlocks
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v TwoCuts
python3 -IB examples.py
python3 -B tests.py
python3 -IB originals/direct_lift_example.py
python3 -IB check.py
python3 -IB originals/search.py --vertices 4 --multiplicity 2 --rank 3
python3 -IB originals/search.py --vertices 5 --multiplicity 1 --rank 4
```

## Authorship

Sarvesh Kapre is the author. OpenAI Codex developed the connectivity refinement and cubic construction and assisted with the original examples, formalization, programs, proof and manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
