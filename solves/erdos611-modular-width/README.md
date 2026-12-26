# Sharp power rounding and transversals in graphs of bounded modular width

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/8bfe58d0686a1b75b893f904f10e0abe272de29b/solves/erdos611-modular-width) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25649731](https://doi.org/10.5281/zenodo.25649731) · [Download the proof ZIP](https://zenodo.org/records/25649731/files/erdos611-modular-width.zip?download=1)

Among r items of weights below one, a random set can always stay strictly below unit weight and include item j with probability at least 1 − wⱼᵖ for p = log₂(r/(r−1)). This exponent is sharp. For graphs of modular width at most r, both τiᵖ and iτᵖ are at most the graph order, where i is the size of a smallest maximal independent set and τ the minimum number of vertices meeting them all.

Sixteen Lean modules check the packing argument, the sharp exponent and the induction for abstract trees. Two exact computations and matching constructions determine both optimal graph exponents through width nine.

Cinna Davis gives a small-weight packing lemma and earlier bounds for bounded modular width. The proof here sharpens the packing exponent and uses the partition condition in both directions. Davis’s separate unrestricted result and the work of Cooper and Hollars give context for the graph question.

[Erdős problem 611](https://www.erdosproblems.com/611) · [Davis on bounded width](https://itsdavis.com/solved-conjectures/docs/bollobas-erdos-tuza-research/) · [Davis on unrestricted graphs](https://itsdavis.com/solved-conjectures/results/erdos-611-clique-transversals/linear-transversals/) · [Cooper and Hollars](https://arxiv.org/abs/2607.15486)

## Replay

Read [SharpTransfer](SharpTransfer.lean) for the packing and partition theorems, then [PowerTree](PowerTree.lean) for the two induction bounds. The graph interpretation, extremal constructions and finite calculations are separate. The Python scripts use only the standard library with Python 3.10 or later. The first four scripts check the original five-vertex census, eighteen labeled graphs, rational constants, construction examples and deliberate errors. [graphs.json](graphs.json) retains the mathematical fields and original file digests. For a short second census run, use `python3 -IB cone.py 7`. The full runs through order nine are more expensive. The C++17 program uses active constraints and integral mixtures with an exact fallback. The Python program independently intersects cones and compares all opposite vertices. Its four columns give the order, number of graphs and numbers of fractional vertices on the two sides. The detailed C++ output includes multiplicities by sorted reduced numerator list with the denominator last. Progress goes to standard error.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v AssembleSlots
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FiniteSplits
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v LargeSlots
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PowerBudgets
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PowerEntry
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PowerPair
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PowerShape
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PowerSplit
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PowerTable
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PowerTail
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PowerTree
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v QuotientPower
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SharpTransfer
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SlotBound
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SlotNumerics
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SmallSlots
python3 -IB check_order_five.py
python3 -IB witnesses.py
python3 -IB parameters.py
python3 -IB tests.py
c++ -O3 -std=c++17 tests.cpp -o tests
./tests
c++ -O3 -std=c++17 census.cpp -o census
./census > observed.txt
cmp observed.txt census.txt
python3 -IB cone.py
```

## Authorship

Sarvesh Kapre is the author. OpenAI ChatGPT assisted the original study. OpenAI Codex developed the sharp packing argument, the graph constructions and the enlarged census, formalized the proofs and drafted the paper. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
