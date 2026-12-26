# Sharp row bounds for contact times of translating simplices

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/02ef3cfeef9c83dd628ff037170a4cc2b78b3b2d/solves/proofmesh-geometry) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25657305](https://doi.org/10.5281/zenodo.25657305) · [Download the proof ZIP](https://zenodo.org/records/25657305/files/proofmesh-geometry.zip?download=1)

Two simplices translate relative to one another. In a fixed barycentric formulation, how many inequalities suffice to prove the first and last times that two of their points meet a coordinatewise tolerance?

In dimension d, one endpoint can require 2d + 1 rows. Certifying both together can require 4d + 2. Proving the window empty can require 2d + 2. Rational examples attain all three bounds, even for exact contact. The counts depend on which constraints are included.

Helly’s theorem gives the upper bounds. Basu, Chen, Conforti and Jiang study optimization certificates. Sherali, Smith and Selim use linear programming for collisions. The paper credits separating axes, collision culling and prior formalization work. The MIT notice for adapted ProofMesh routines is included.

[Eberly on moving convex objects](https://www.geometrictools.com/Documentation/MethodOfSeparatingAxes.pdf) · [Helly systems and certificates](https://arxiv.org/abs/2111.05225) · [Collision models](https://doi.org/10.1016/S0377-2217(00)00324-6) · [Formalized duality](https://doi.org/10.46298/afm.14253) · [Subspace self-collision culling](https://viterbi-web.usc.edu/~jbarbic/selfCD/) · [Energy-based self-collision culling](https://www.cs.cornell.edu/projects/escc/) · [IEEE arithmetic](https://docs.oracle.com/cd/E19957-01/806-3568/ncg_math.html) · [PLY format](https://www.loc.gov/preservation/digital/formats/fdd/fdd000501.shtml)

## Replay

The [interval proof](ExactTime.lean) uses exact elimination. [SmallSupports](SmallSupports.lean), [SharpTriangleSupports](SharpTriangleSupports.lean) and [ExactContactSupports](ExactContactSupports.lean) cover the real seven-variable problem with every row counted. The other dimensions and fixed normalizations have written proofs. [ToleranceTransfer](ToleranceTransfer.lean) treats input errors. [DeliveredBytes](DeliveredBytes.lean) includes both complete PLY samples. Run the following checks with Python 3.10 or later. [Replay](replay.txt) lists the checked statements, hashes and measurements. [ProofMesh license](ProofMesh-license.txt) covers the adapted routines.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v DeliveredBytes
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ExactContactSupports
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ExactTime
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v MovingTriangles
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v RationalProjection
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SharpTriangleSupports
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SmallSupports
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ToleranceTransfer
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v TranslationProof
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v TwoPanels
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v WindowCertificate
python3 -IB supports.py
python3 -IB delivered.py
```

## Authorship

Sarvesh Kapre directed the geometry study. OpenAI Codex assisted with the construction, proof, formalization, checks and writing. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
