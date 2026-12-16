# Independent sampling from sparse ternary linear blocks

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/88e7ed70535f4c5e4044291784a97957db27a374/solves/trifferent-asymptotic-estimates) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269413](https://doi.org/10.5281/zenodo.25269413) · [Download the proof ZIP](https://zenodo.org/records/25269413/files/trifferent-asymptotic-estimates-lean-v1.0.0.zip?download=1)

Sample three independent words of a linear ternary code. When every column uses at most two coordinates in a basis of columns, the probability of missing a rainbow is at least (5/9)^(n/2). Only sums of tetracodes attain equality.

A signed graph argument handles arbitrarily many rows. An independent enumeration proves the inequality for every generator of rank at most four. The general higher-rank question is open in this work.

Körner and Marton used the tetracode. The sampling calculation, overlapping construction and box-counting method follow Bhandari and Khetan. Yuan and Zhu give other blocks. Sun and Ge and, separately, Girardi, Della Fiore, Lami and Dalai have since obtained stronger general asymptotic bounds.

[Bhandari and Khetan](https://arxiv.org/abs/2611.33212v1) · [Yuan and Zhu](https://arxiv.org/abs/2611.11262) · [Sun and Ge](https://arxiv.org/abs/2612.20852) · [Girardi and coauthors](https://arxiv.org/abs/2612.20309)

## Replay

[TernaryRanks.lean](TernaryRanks.lean) proves the count for arbitrary linear maps. [ExtensionBounds.lean](ExtensionBounds.lean) checks the arithmetic of the signed graph proof given the counting inequalities. The graph and conditioning arguments are in the paper. Use a C++17 compiler supporting 128-bit unsigned integers and Python 3.11 or later with assertions enabled. The two output comparisons use exact integers. The graph programs check the full signed range through five vertices and an optional local enumeration for simple edges.

[The parameter note](PARAMETER_REFINEMENT.md) and [the upper comparison](UpperConstantProof.md) give the two earlier calculations within the methods of Bhandari and Khetan. See [the data guide](INDEPENDENT_VERIFIER.md) and [finite upper checks](audit_upper.json). The last two Lean modules check port and parameter inequalities and a conditional degree sum. The certificate programs and the full asymptotic arguments are separate.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ExtensionBounds
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ParameterCuts
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v TernaryRanks
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v UpperConstant
c++ -O3 -std=c++17 verify_blocks.cpp -o verify_blocks
c++ -O3 -std=c++17 linear_blocks.cpp -o linear_blocks
./verify_blocks > bitsets.out
./linear_blocks 3 13 > ranks.out
./linear_blocks 4 11 >> ranks.out
python3 -IB check.py bitsets.out ranks.out
c++ -O3 -std=c++17 signed.cpp -o signed
./signed
python3 -IB local_crosscheck.py
c++ -O3 -std=c++17 recount.cpp -o recount
python3 -IB products.py
python3 -IB audit_upper.py
```

## Authorship

Sarvesh Kapre used OpenAI Codex to develop the arguments, formalize lemmas, implement and replay the checks, adapt the subdivision data and draft the paper. The original code has an [MIT license](LICENSE). The two witness files adapt Bhandari and Khetan’s subdivision data under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [data guide](INDEPENDENT_VERIFIER.md) describes the changes. The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
