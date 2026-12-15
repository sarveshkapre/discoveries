# Binary orthogonal arrays at consecutive strengths

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/df64222aeef8b3ac95a1e6ee547f3582fc339426/solves/orthogonal-array-count) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25228346](https://doi.org/10.5281/zenodo.25228346) · [Download the proof ZIP](https://zenodo.org/records/25228346/files/orthogonal-array-count-lean-v1.0.0.zip?download=1)

For binary orthogonal arrays with d + 2 columns and even strength d, the number of classes at index λ agrees with the count at strength d + 1 and d + 3 columns until λ = 2(d + 3). At and above that index, the extra classes are counted by the higher-strength sequence shifted by 2(d + 3).

The recurrence and the least periods follow from the signed parameters. Direct counts agree for all 520 strength-index pairs tested and all 136 published table entries. Lean checks the four-column odd-index count, the marked gaps and the recurrence on parameter sets.

The general comparison uses John Stufken and Boxin Tang’s classification. Colin Barker gave the empirical four-column series and Sean A. Irvine posed the partial-sum conjecture. @julianibarz supplied a public Lean proof of that special case.

[Original question](https://oeis.org/A130145) · [Stufken and Tang’s classification](https://doi.org/10.1214/009053606000001325) · [Prior four-column proof](https://github.com/lefttosolve2/open-math-agents/pull/51035) · [Colored partitions](https://oeis.org/A115266)

## Replay

`A130145Classification.lean` checks the count of actual isomorphism classes at strength two and positive odd indices at least three. `MarkedGaps.lean` checks removing and restoring a unit at a marked drop. `StrengthPair.lean` proves the sign transformation and recurrence for finite fibers of a common weight. The reduction of the general Stufken–Tang tuples, generating functions and pole argument are written in the paper. The counters compare the original tuple conditions with the series at strengths 2 through 11 and indices 1 through 52. The last check tests the period calculation through strength 299.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v A130145Arrays
lake env leanchecker -v A130145CanonicalFeasible
lake env leanchecker -v A130145CanonicalForm
lake env leanchecker -v A130145Classification
lake env leanchecker -v A130145Count
lake env leanchecker -v A130145Normal
lake env leanchecker -v A130145NormalizeSpectrum
lake env leanchecker -v A130145Rows
lake env leanchecker -v A130145Spectrum
lake env leanchecker -v A130145SpectrumAction
lake env leanchecker -v A130145SpectrumSignature
lake env leanchecker -v A130145Walsh
lake env leanchecker -v MarkedGaps
lake env leanchecker -v StrengthPair
python3 -IB compare.py
python3 -IB strength_pairs.py
python3 -IB check_periods.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex developed the consecutive-strength argument and helped with the mathematical exposition, Lean proofs and independent checks. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
