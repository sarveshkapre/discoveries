# The vertex formulation of Erdős problem 580 at orders 28 through 33

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/7b828ca48b79d3bcec9910a2145bc0064c4ba86f/solves/erdos-tree-orders) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268390](https://doi.org/10.5281/zenodo.25268390) · [Download the proof ZIP](https://zenodo.org/records/25268390/files/erdos-tree-orders-lean-v1.0.0.zip?download=1)

If at least half the vertices of a graph have degree at least half its order, must it contain every tree on at most half as many vertices? I give a computer-assisted proof for graphs on 28 through 33 vertices. Copies may have extra edges.

Two generators agree on 30,220 tree types. All 21,805 remaining tree and cycle cases close. Lean checks the extension and counting lemmas. The finite search runs in Python and C++. The unrestricted problem and the stronger bound on tree edges are outside this result.

This proof builds on Bruno Marquez Rivera’s reductions and the Erdős–Sós theorem. Zeraoulia, Marshall, Jain and Marquez Rivera had already reported finite results through 19, 21, 25 and 27, respectively. The separate note through 21 is a reconstruction.

[Erdős 580](https://www.erdosproblems.com/580) · [Marquez Rivera through 27](https://github.com/bmr3/Erdos580Public/tree/77e1c7857e60249344d0968e4852c96af2d2acd6) · [Earlier finite results](https://www.erdosproblemaday.com/day/580-trees-in-half-dense-graphs-every-n-up-to-27-lean-proof-rebuilt) · [Riordan and Scott](https://arxiv.org/abs/2609.15893v3) · [Piguet and Stein](https://arxiv.org/abs/0712.3382) · [Erdős–Gallai bound](https://arxiv.org/abs/1704.02866)

## Replay

The finite verification needs Python 3.10 or newer and a C++17 compiler with unsigned 128-bit integers. Keep assertions on. The two tree generators must agree, and every printed search decision must close. The last command in the loop checks the row count, input, trace and digests against [expected.json](expected.json). A different trace needs investigation. The check includes no downloaded certificates. The [separate written note](through21.md) reconstructs the smaller range.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SharedNeighbor
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v TreeCapacity
python3 -B test_cases.py
for k in 14 15 16; do
  python3 -IB tree_cases.py "$k" > "cases-$k.txt" || exit 1
  c++ -O3 -std=c++17 -DSIZE="$k" cycles.cpp -o "cycles-$k" || exit 1
  "./cycles-$k" < "cases-$k.txt" > "trace-$k.txt" || exit 1
  python3 -IB check_trace.py "$k" "cases-$k.txt" "trace-$k.txt" || exit 1
done
```

## Authorship

Sarvesh Kapre used OpenAI Codex to develop the argument, implement and replay the searches, formalize the supporting lemmas and draft the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
