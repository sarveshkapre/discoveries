# Rooted power-of-two cycles in covers of the Markström graph

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/29733626d6463898c83460236590f5ebac275707/solves/markstrom-covers) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268782](https://doi.org/10.5281/zenodo.25268782) · [Download the proof ZIP](https://zenodo.org/records/25268782/files/markstrom-covers-lean-v1.0.0.zip?download=1)

In any abelian voltage cover of the 24-vertex Markström graph, every vertex lies on a simple cycle of length 8, 16 or 32. A connected five-sheet example needs 32. The proof allows infinite groups and torsion.

The eight root cases use 737 nodes. Lean checks the voltage implications, and Python checks the graph witnesses. With arbitrary permutations of three sheets, 16-cycles meet at least 17 of the 24 fibers, sharply. For cyclic lifts on five or seven sheets, exactly two and fourteen graph types respectively avoid 4-, 8- and 16-cycles.

Cinna Davis obtained a sharp bound on a subdivided tetrahedron. MathLab proved a vertex theorem for the Petersen graph. The supplement uses Ducoffe and Dumitru’s descent and Garcia’s gadgets. The unrestricted Erdős–Gyárfás question remains open.

[Erdős 64](https://www.erdosproblems.com/64) · [Markström graph](https://mathworld.wolfram.com/MarkstroemGraph.html) · [Davis on a subdivided tetrahedron](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/proof/) · [MathLab on Petersen covers](https://hexagonmath.org/2612.01080v1) · [Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594) · [Garcia](https://arxiv.org/abs/2609.04686)

## Replay

Use Python 3.10 or later with assertions enabled, and a C++17 compiler with unsigned 128-bit integers. The [rooted trees](roots.json) reference the ordered cycles in [the graph data](base.json). The emitter checks every supplied root module against the trees. In a separate directory with these data and scripts it can regenerate missing root modules. The [five-sheet witnesses](five.json) and [sharp example](sharp.json) use vertex number 5u + z. The [supplement](supplement.md) explains the binary argument, [layer counts](layers.txt) and [mixed replacement certificate](mixed_tree.txt). The C++ search at deficit ten retains up to 270,217 graphs per layer.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v DescentBounds
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v IntegralVoltages
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Root0
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Root1
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Root10
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Root11
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Root18
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Root2
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Root21
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Root9
python3 -B verify_roots.py
python3 -B emit_lean.py
python3 -B check_fibers.py
python3 -IB verify_mixed.py
c++ -O3 -std=c++17 layers.cpp -o layers
./layers 10 > layers.out
cmp layers.txt layers.out
```

## Authorship

Sarvesh Kapre used OpenAI Codex to develop arguments, search for and verify certificates, formalize voltage and counting implications, and draft the paper. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
