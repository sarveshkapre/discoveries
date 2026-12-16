# Two ranks from the wiring of a circuit with feedback

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/2bdf6417c1af2fd7bd8d86d33fb6eb5462548bf3/solves/sharing-and-feedback-rank) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269267](https://doi.org/10.5281/zenodo.25269267) · [Download the proof ZIP](https://zenodo.org/records/25269267/files/sharing-and-feedback-rank-lean-v1.0.0.zip?download=1)

The zero entries of a circuit’s universal matrix can be covered optimally by tracing one arm of each gate. Allowing both arms gives its zero-indicator rank over any field. The two counts also give exact maxima for formulas with a fixed number of roots.

At a feedback cost of k ≥ 3, the largest field rank requiring more than k ordinary gates is 3ᵏ − 4. Lean checks the rank and threshold results. The exact cost comparison and the forest argument have written proofs.

Pjscruggs gave the ordinary rank bound. This work builds on the earlier three-intersection example, Kapre’s sharing result and follow-up comments, and the classical factorization for matrices of intersections.

[Star intersection discussion](https://github.com/open-goat/pequalnp-proofs/discussions/19729) · [Earlier sharing theorem](https://github.com/sarveshkapre/pequalnp-proofs/blob/67ff702514e53dbcc397068ca5c91014a4a9d70e/notes/star-intersection-atlas/sharing-rank/THEOREM.md) · [Boolean rank discussion](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19919194) · [Field rank discussion](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19920366) · [Previous Lean proofs for sharing](https://github.com/sarveshkapre/pequalnp-proofs/tree/67ff702514e53dbcc397068ca5c91014a4a9d70e/lean/PEqualNP/SharingRank) · [Pjscruggs on the rank bound](https://github.com/pjscruggs/pequalnp-proofs/blob/7da7d81614b93ea808c11ac27f27136942fec385/notes/star-intersection-atlas/larger-planes.md) · [Three-intersection example](https://github.com/open-goat/pequalnp-proofs/discussions/23239) · [Knop, Lovett, McGuire and Yuan, Claim 4.1](https://arxiv.org/abs/2010.08994)

## Replay

The five Python programs use the standard library. Run with assertions enabled. The last program imports check_feedback_field_rank from this directory. The twelve Lean modules include a standalone proof of the numerical inequalities for the two formula recurrences. The earlier fifteen sharing modules are linked at their original revision.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v FeedbackDeletion
lake env leanchecker -v FeedbackExpansion
lake env leanchecker -v FeedbackExtremalRank
lake env leanchecker -v FieldRankThreshold
lake env leanchecker -v FormulaCounts
lake env leanchecker -v MaskFibers
lake env leanchecker -v OneShortMask
lake env leanchecker -v OrientationRectangles
lake env leanchecker -v TernaryCuts
lake env leanchecker -v TernaryFibers
lake env leanchecker -v UniversalFeedbackRank
lake env leanchecker -v ZetaRank
python3 -IB check_boolean_rank.py
python3 -IB check_cyclic_rank_parallel.py
python3 -IB check_feedback_defect.py
python3 -IB check_feedback_field_rank.py
python3 -Bs formula_extrema.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex contributed to the arguments, formal proofs, programs, checks and preprint. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
