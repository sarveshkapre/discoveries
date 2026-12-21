# A finite-degree gap and two certificates for lattice packing in dimension four

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/2eaa1697f3b8bfcb34c8d936cbcd9b436707047d/solves/packing-4d-degree13) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268905](https://doi.org/10.5281/zenodo.25268905) · [Download the proof ZIP](https://zenodo.org/records/25268905/files/packing-4d-degree13-lean-v1.0.0.zip?download=1)

A finite set of lattice shells gives a uniform positive gap above π²/16 for the Gaussian lattice three-point certificates with a fixed sum-of-squares degree on the coordinate axes. At level 13 the density gap exceeds 1.5 × 10⁻²⁰. At that same level, revised feasible points give the upper bounds 0.616858174837933 and 0.616858081527365, rounded upward.

Six Lean modules check the shell convolution, interpolation, arithmetic and the gap from the retained-shell inequality. Arb verifies 964 and 990 equations with 20 and 25 positive-definite blocks at 768, 896 and 1,024 bits. Both changes are smaller than the paper’s printed precision.

Henry Cohn, David de Laat and Andrew Salmon supplied the two programs and archived inputs. The new comparison is with those two specific feasible points. It does not improve the known optimal lattice density or resolve their unrestricted sharpness conjecture.

[Three-point bounds for sphere packing](https://arxiv.org/abs/2206.15373) · [Numerical data at MIT](https://hdl.handle.net/1721.1/143590) · [Original axis constraints](https://arxiv.org/pdf/2206.15373#page=28)

## Replay

The paper derives the retained-shell inequality from Poisson summation. [DensityGap](DensityGap.lean) proves the implication at level 13, [ShellCount](ShellCount.lean) verifies the counts by convolution and [DensityRounding](DensityRounding.lean) checks all four conversions. The Gram calculations are separate. Put ThreePointSpherePacking.tar from the [MIT deposit](https://hdl.handle.net/1721.1/143590) in this directory. Use CPython 3.12, python-flint 0.8.0 and assertions enabled. The verifier reads six named data members by hash. It does not run code from that tar. Optional search reconstruction uses NumPy 2.3.5. Run `python3 -B joint/numerical/search.py --archive ThreePointSpherePacking.tar --directions 8 --steps 5 --out ordinary-rebuilt.json` and repeat with `--strong` and a different output name. Both runs reproduced the corresponding input JSON exactly here. Floating-point search can vary by platform. The interval checks use the fixed JSONs.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v AxisGap
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v AxisGaussian
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v AxisTable
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v DensityGap
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v DensityRounding
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ShellCount
python3 -IB certify.py ThreePointSpherePacking.tar --bits 768 896 1024
```

## Authorship

Sarvesh Kapre is the author. OpenAI Codex assisted with the search and certification, developed the quantitative interpolation argument, and generated code, formal proofs and manuscript text. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
