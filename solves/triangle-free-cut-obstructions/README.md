# Edge bipartization in small triangle-free graphs and in Mycielski cycles

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/1b0e5135b28e9dccb2f949441916f468ad19a05c/solves/triangle-free-cut-obstructions) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269410](https://doi.org/10.5281/zenodo.25269410) · [Download the proof ZIP](https://zenodo.org/records/25269410/files/triangle-free-cut-obstructions-lean-v1.0.0.zip?download=1)

How many edges must you remove from a triangle-free graph so that two colors suffice? I classified all maximizers up to relabeling through 21 vertices and proved when a third color can repair a nearly perfect cut.

At orders 14 and 19 the maxima are 7 and 13. All six extremizers at these orders need four colors. At 15 and 20 the unique maximizers are balanced blow-ups of a pentagon. The C++ search and Python checks are separate from the four Lean modules. A proposed route to the square-root case of Erdős 74 fails because its blocks would be four-colorable.

The generation uses the method of Brandt, Brinkmann and Harmuth. The tables are finite. GPT-6 Astra exhibited a diverging rate that refutes the universal statement in Erdős 74. The proof here addresses a different finite hypothesis.

[Erdős 23](https://www.erdosproblems.com/23) · [Maximal triangle-free graphs](https://caagt.ugent.be/mtf/) · [House of Graphs counts](https://houseofgraphs.org/MTF) · [Connected graph counts](https://oeis.org/A024607) · [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179) · [Rödl and Tuza](https://doi.org/10.1016/0095-8956(85)90066-8) · [Erdős 74](https://www.erdosproblems.com/74) · [External disproof](https://github.com/tadamcz/erdos74/tree/e127ee587c7c91267eecdb3569443d2b0ad64b52)

## Replay

Use a C++17 compiler supporting unsigned 128-bit integers and Python 3.10 or newer with assertions enabled. The longest run keeps millions of small graphs in memory. In [saturation.txt](saturation.txt) the columns are order, retained maximal classes, maximum cost, maximal ties and all ties. The filters apply only after order 18. In [extremal.txt](extremal.txt) the first fields are order, cost and the indicator of maximality. Each remaining integer is a neighborhood mask, in vertex order starting at zero. The separate [connected census](through12.tsv) lists family, order, chromatic number, cost and multiplicity. The selected examples use order, chromatic number, cost and masks. The [hereditary note](hereditary.md) records the correction and the quantifiers in the earlier argument.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CutExtension
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v HereditaryPeeling
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v MatchingParity
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ShadowCost
c++ -std=c++17 -O3 saturate.cpp -o saturate
./saturate > layers.out 2> graphs.out
cmp saturation.txt layers.out
cmp extremal.txt graphs.out
c++ -std=c++17 -O3 census.cpp -o census
./census > hist.out 2> examples.out
cmp through12.tsv hist.out
cmp selected.txt examples.out
python3 -IB verify.py
python3 -IB check_extrema.py
python3 -IB check_cuts.py
python3 -IB check_models.py
c++ -std=c++17 -O3 endpoints.cpp -o endpoints
./endpoints
```

## Authorship

Sarvesh Kapre used OpenAI Codex to develop and check arguments, write and run the enumerations, formalize supporting results and draft the paper. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
