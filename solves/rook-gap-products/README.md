# Binary gaps and maximal rook placements on a triangle

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/5ae691366a525e9784149cd5d404ad72cecd915e/solves/rook-gap-products) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25227894](https://doi.org/10.5281/zenodo.25227894) · [Download the proof ZIP](https://zenodo.org/records/25227894/files/rook-gap-products-lean-v1.0.0.zip?download=1)

A binary recurrence and a triangular rook board give two counts by weighted gaps. The discrepancy at an odd number of marks cancels the discrepancy at the next even number. The same gap weights give a factorial cube on alternating binary words.

Lean verifies uniqueness of the recurrence, the factorial cube and the formal series cancellation. A separate program checks 16,384 inputs and directly counts maximal placements through side nine. The board correspondence is proved in writing.

Kurkov proposed the two identities. Peter Taylor and Max Alekseyev gave more general formulas in 2021 that already imply them. This note gives a direct explanation by block endpoints and a Lean verification of the algebra.

[Original question](https://oeis.org/A290615) · [Peter Taylor’s cube formula](https://mathoverflow.net/a/404182) · [Max Alekseyev’s gap product](https://mathoverflow.net/a/405996) · [Partial sums by bit length](https://mathoverflow.net/a/406085) · [Prior-work discussion](https://github.com/lefttosolve2/open-math-agents/issues/266568)

## Replay

`GapWeights.lean` proves existence and uniqueness of the recurrence and the factorial-cube formula. `GapSeries.lean` verifies the paired finite sums of power series over the rationals. The Python 3.10+ check uses exact integers and enumerates placements independently of the recurrence. Leave assertions enabled.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v GapSeries
lake env leanchecker -v GapWeights
python3 -IB check.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex developed arguments, wrote the Lean proofs and verification code and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
