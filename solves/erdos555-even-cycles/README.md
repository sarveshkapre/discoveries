# The exact period of the largest cyclic coloring avoiding an even cycle

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/576064e1e4db5dcb2fd3e4a1c999f172295aaa81/solves/erdos555-even-cycles) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268388](https://doi.org/10.5281/zenodo.25268388) · [Download the proof ZIP](https://zenodo.org/records/25268388/files/erdos555-even-cycles-lean-v1.0.0.zip?download=1)

For a fixed even length L, let F(k) be the largest cyclic group admitting a translation-invariant edge coloring with at most k colors and no monochromatic cycle of length L. For every even L ≥ 6 the least period of F(k) − 2k − 1 is half the least common multiple of 1 through L. At length four the correction is zero.

The subgroup criterion gives an exact minimum palette and a count at every palette size. Six Lean modules verify components. The general period proof is in the paper. The unrestricted Ramsey problem remains open.

Alspach, Bendit and Maitland proved the even-cycle theorem for abelian Cayley graphs used in the reduction. The vector-space case uses Khare’s covering result. Ten finite checks reproduce constructions of Dzido, Nowik and Szuca.

[Erdős problem 555](https://www.erdosproblems.com/555) · [Pancyclicity theorem](https://doi.org/10.1002/jgt.21708) · [Subspace covers](https://arxiv.org/abs/0803.2746) · [Even-cycle constructions](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v12i1n13/pdf/)

## Replay

Use Python 3.9 or later with assertions enabled and a C++17 compiler. The Lean modules check two square constructions, the abstract palette argument, monotonicity of savings, finite optimization and period tests, and the six-cycle optimization given its divisor formula. The general prime-power construction and the reduction using the Cayley graph theorem are written proofs. The Python path search tests every step set up to order 20. Its independent partition counts agree on 200 parameter pairs and 1,400 palette counts. The period checker exercises 13,027 witnesses at even lengths 6 through 500. The older unrestricted table in [labelled.txt](labelled.txt) lists the order, palette size, cycle length and count. The separate verifier checks 15 certificates including a negative control. Run the commands from this directory.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CyclicThreshold
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v DistanceColors
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v DistanceSquare
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v DivisorDefect
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PeriodWitness
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SixCycleBonus
python3 -IB formula.py > computed.txt
cmp computed.txt offsets.txt
python3 -B period.py > periods.txt
cmp periods.txt witness.txt
c++ -std=c++17 -O3 count.cpp -o count
./count > counts.txt
cmp counts.txt labelled.txt
python3 -IB check.py counts.txt > checks.txt
cmp checks.txt enumeration.txt
```

## Authorship

Sarvesh Kapre is the author. OpenAI Codex assisted with the derivations, formalization, programming, literature checks and writing. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
