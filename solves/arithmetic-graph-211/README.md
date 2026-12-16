# A period bound for 212-colorings of the arithmetic graph at 211

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/008d30e60a6082fc36aa270de1487864a77bcc34/solves/arithmetic-graph-211) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25267164](https://doi.org/10.5281/zenodo.25267164) · [Download the proof ZIP](https://zenodo.org/records/25267164/files/arithmetic-graph-211-lean-v1.0.0.zip?download=1)

Any 212-coloring of the arithmetic graph at 211 that is periodic in the prime exponents has period index at least 846. The color assigned to each residue class is unrestricted. The proof combines packing, projection, a rank map for small gaps and two independent finite searches.

The threshold excludes translation-equivariant colorings and more general periodic assignments with at most 845 residue classes. At order 212 the 169 labels with no prime factor above 59 still fit. The three additional labels with largest prime factor 61 make the assignment impossible. The unrestricted choice between 212 and 213 colors is outside this result.

Lujia Wang and Ruihua Wang proved the chromatic bounds and supplied the earlier 213-color assignment used by the restricted lift test. The logarithm obstruction is due to Blackburn and McKee. The paper credits de Caen, Gregory, Hughes and Kreher for prior near-factorization work and wtho704 and marcusbuffett for the earlier formalization.

[Obstructions to coloring arithmetic graphs](https://arxiv.org/abs/2609.15081v1) · [Blackburn and McKee, section 9.3](https://doi.org/10.1090/S0025-5718-2011-02510-X) · [Near-factors of finite groups](https://combinatorialpress.com/ars-articles/volume-029-ars-articles/near-factors-of-finite-groups/) · [Earlier 211-color obstruction](https://github.com/lefttosolve2/open-math-agents/pull/21635) · [Earlier graph formulation](https://github.com/lefttosolve2/open-math-agents/pull/56748)

## Replay

Use Python 3.9 or later with assertions, a 64-bit system and GCC or Clang supporting C++17. The first command creates a new directory for the generated tables and compares their SHA-256 digests, coverage and counts. Expect hours for the full enumeration. Use an unused directory name. The second command checks existing output without recompiling. The remaining commands are optional historical tests. [historical.py](historical.py) runs the two earlier traversals and a third that updates the matching cut dynamically. The independent prefix enumeration does not rely on any matching heuristic. The earlier [lift test](originals/lift.py) concerns only specified transforms of Wang and Wang’s Appendix A table. Six Lean modules cover the packing inequalities, index list, projection, two-hole algebra, rank argument, four-point reduction and positive controls. The enumeration and the classification of the small quotients are separate from the formal proofs.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ArithmeticControls
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FourTranslates
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v GapCompression
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v RainbowPacking
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SmallDefect
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v TilingProjection
python3 -IB reproduce.py counts --jobs 4
python3 -IB reproduce.py counts --verify-existing
python3 -IB historical.py --jobs 2 > earlier.txt
cmp earlier.txt historical.txt
python3 -IB originals/lift.py > lifts.txt
cmp lifts.txt lift-replay.txt
```

## Authorship

Sarvesh Kapre is the author. OpenAI Codex assisted with mathematical arguments, programming, Lean proofs, literature checks and writing. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
