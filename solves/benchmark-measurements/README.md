# Rare labels, stopped scores and signs in polynomial products

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/f24213c0814357a876d8c043d41b7d0192558e15/solves/benchmark-measurements) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25649690](https://doi.org/10.5281/zenodo.25649690) · [Download the proof ZIP](https://zenodo.org/records/25649690/files/benchmark-measurements.zip?download=1)

A random map sends M inputs to M boxes. Every two inputs land independently and uniformly. A separate experiment marks boxes with three-wise independence. We determine the limiting minimum chance of hitting a mark, bound the finite error and describe the maps that approach the minimum. Two further examples concern early stopping and signed polynomial products.

The limiting hit probability reaches one half at an expected 1.5 marks. The optimal occupancy pattern changes at 23/14. For a 17-of-20 stopping rule, an explicit pair of populations requires 83,159 records to tell apart with 75% accuracy. Five random signed products suffice to identify every fixed wrap sign with probability above 95%.

Prékopa studied bounds from binomial moments. Pătrașcu and Thorup studied structured random maps. DeVeaux, Kane and Zelterman describe the stopping rule, and Ipsen and Selee study the matrix norm used in the inverse bound. Fluri and coauthors motivated the 17-of-20 example. NIST provides the polynomial parameters. All data here are synthetic.

[Stopped negative binomial sampling](https://arxiv.org/abs/1508.01264) · [Prékopa on probability bounds](https://doi.org/10.1287/opre.38.2.227) · [Pătrașcu and Thorup](https://arxiv.org/abs/1011.5200) · [Ipsen and Selee](https://doi.org/10.1137/090752948) · [Fluri and coauthors](https://arxiv.org/abs/2607.18538) · [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203)

## Replay

[TupleVariance](TupleVariance.lean) checks the two uses of Cauchy–Schwarz. [TripleMoment](TripleMoment.lean), [MomentMargin](MomentMargin.lean) and [OccupancyStability](OccupancyStability.lean) handle the scalar estimates. [ScoreRecovery](ScoreRecovery.lean) contains the diameter bound given a decomposition, the audit inequality and the overlap identity. [SignedProducts](SignedProducts.lean) proves the sign test, recurrence and discrete tail bound. The probability reductions, asymptotic classification and computations require separate review. In a fresh copy, Python 3.10 or later with the standard library runs all eight reports. [Refinements](refinements.json) gives the tight enclosure and the exact two-population test. The original numerical reports retain the earlier bounds. [Replay](replay.txt) records the checked declarations and output hashes.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v MomentMargin
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v OccupancyStability
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ScoreRecovery
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v SignedProducts
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v TripleMoment
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v TupleVariance
python3 -IB replay.py
```

## Authorship

Sarvesh Kapre directed the research. OpenAI Codex developed the arguments, strengthened the bounds, wrote the formal checks and programs, and drafted the paper. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
