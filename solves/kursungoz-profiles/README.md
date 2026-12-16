# Log-concavity for component profiles and minor inequalities for growing boxes

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/67e6bd752101c4eff4e7bdc9cea71a8496726588/solves/kursungoz-profiles) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268778](https://doi.org/10.5281/zenodo.25268778) · [Download the proof ZIP](https://zenodo.org/records/25268778/files/kursungoz-profiles-lean-v1.0.0.zip?download=1)

The coefficients are log-concave for every two-part profile and for one part of size three or four with any number of singletons. The size-four inequalities are strict. For sums of products of d growing q-integers with arbitrary positive offsets, the minor at i and j increases weakly at every growth step when j ≥ (d−1)i.

Twelve Lean modules check the two-part estimates, the rectangular rank comparison, the charge bound and all 32 size-four polynomial cases. A separate rational checker verifies 728 interpolation points. The paper gives the generating function identities and higher-dimensional decomposition.

Kurşungöz posed the unimodality question. Cinna Davis gives a proposed general proof of unimodality. These coefficient inequalities strengthen the conclusion for specific families. General profile log-concavity and the middle ranks of arbitrary weighted boxes remain unresolved here.

[Kurşungöz’s recurrence](https://arxiv.org/html/2502.17117v1) · [Davis’s proposed unimodality proof](https://itsdavis.com/solved-conjectures/results/kursungoz-generalized-q-bessel/) · [Gessel’s q-exponential formula](https://doi.org/10.1016/0012-365X(82)90189-3)

## Replay

The paper derives three coefficient formulas used by [FourShape](FourShape.lean). The chamber files check the signs by normalizing integer polynomials, independently of the certificate JSON. The JSON preserves the original November status, before the Lean checks. Run both Python scripts with assertions enabled. The first regenerates the verification summary. The original optional generator uses SymPy. [BoxRanks](BoxRanks.lean) proves the lower-half comparison on rectangles. [Compensation](Compensation.lean) checks the bound for the unmatched ranks after the interval decomposition in the paper.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v BoxEnds
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v BoxRanks
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v Compensation
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FourCounts
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FourCover
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FourFirst
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FourJoins
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FourLast
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FourLead
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FourShape
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FourSteady
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ProfileMinors
python3 -IB verify_r4_lc_certificates.py
python3 -IB tests.py
```

## Authorship

Sarvesh Kapre is the author. OpenAI Codex contributed to the arguments, explored examples and generated code, Lean proofs and manuscript text. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
