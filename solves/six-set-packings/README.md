# Ten-block stability of a six-set packing on 58 points

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/a6f5c10ee4bfdd509cd6511633d6393ad6b356d1/solves/six-set-packings) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269263](https://doi.org/10.5281/zenodo.25269263) · [Download the proof ZIP](https://zenodo.org/records/25269263/files/six-set-packings-lean-v1.0.0.zip?download=1)

Two exhaustive searches show that every packing of at least 99 six-sets on the same 58 points sharing 89 or more blocks with Boisclair’s example equals the original. The search uses its symmetries to fix one new block. The replacements may break every symmetry.

The exchange bound is computational. Lean verifies the reduction and structural restrictions on 56 to 58 points. The minimum order for 100 blocks remains between 56 and 59 in this work.

Elaqqad asked the question. Jordan Boisclair constructed both examples used here, listed under Bo by Andries Brouwer. The earlier report by qingzhumengxiao-math treated up to five removals. Vedran Krčadinac supplied the catalogue of 45-point designs.

[Original question](https://mathoverflow.net/questions/349545) · [Boisclair’s examples in Brouwer’s table](https://aeb.win.tue.nl/codes/Andw.html) · [Earlier five-block calculation](https://isitsolved.com/journal/2612.00727/excluding-exchanges-of-at-most-five-blocks-in-a-fixed) · [Krčadinac’s Steiner designs](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html) · [Resolvable designs at order 45](https://bica.the-ica.org/Volumes/84/Reprints/BICA2018-07-Main-Reprint.pdf)

## Replay

Save the three published inputs under their original names in `data/` beside the scripts. The files are [a58.10.6.99H](https://aeb.win.tue.nl/codes/cwc/d10/a58.10.6.99H), [a59.10.6.100H](https://aeb.win.tue.nl/codes/cwc/d10/a59.10.6.100H), [2-45-5-1.des.gz](https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-45-5-1.des.gz). Use an empty `scratch/` directory, Python 3.11 or later and a C++20 compiler with 128-bit unsigned integers. `checks.py` compares the inputs with pinned SHA-256 digests. The 100 blocks encoded in `PackingWitness.lean` record Boisclair’s mathematical example. The MIT license covers this project’s original code.

The `codes` and `exchanges` modes and the four C++ programs below reproduce the main computation. `extend` uses the smallest representative of each orbit. `cross` uses the largest, directly counts intersections and indexes disjoint groups of owners. Both use the same point permutations. `tally` counts orbit sizes. The columns are documented in [the log](replay.txt). Budget ten and the cross-check may take several minutes and substantial memory.

The remaining modes check the supplemental results. The compressed text files contain numeric samples for `phases`. `heuristics` tests particular random seeds. Heuristic results can vary by standard library and do not certify impossibility. Four additional exploratory programs, `seed_orbit_repair.cpp`, `sixfold_profiles.cpp`, `sixfold_search.cpp` and `steiner_color.cpp`, passed syntax checks. The paper uses no search outcome from those four programs as a proof.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v ExchangeAnchor
lake env leanchecker -v GroupDesign
lake env leanchecker -v Leave
lake env leanchecker -v OrbitProfiles
lake env leanchecker -v PackingBound
lake env leanchecker -v PackingWitness
lake env leanchecker -v PlaneBound
mkdir -p scratch
python3 checks.py codes data scratch
python3 checks.py exchanges data scratch
seed=data/a58.10.6.99H
python3 autos.py "$seed" > scratch/automorphisms.txt
for name in test_exchange tally extend cross
do
  c++ -O3 -std=c++20 "$name.cpp" -o "scratch/$name" || exit 1
done
scratch/test_exchange "$seed" scratch/automorphisms.txt
scratch/tally "$seed" scratch/automorphisms.txt
for k in 6 7 8 9 10
do
  scratch/extend "$seed" scratch/automorphisms.txt "$k" 0 || exit 1
done
scratch/cross "$seed" scratch/automorphisms.txt
for mode in coordinates symmetry steiner plane phases heuristics
do
  python3 checks.py "$mode" data scratch || exit 1
done
```

## Authorship

Sarvesh Kapre directed the project. OpenAI Codex developed arguments, wrote Lean and search code, ran checks and drafted the preprint. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
