# How far feedback must fall below maximum rank

Circuit complexity · 2026-12-15 · Sharp threshold

**Question.** Can feedback save a gate when the zero matrix is within three of the maximum field rank?

**Result.** No. On a universal k-gate host, 3ᵏ − R ≥ 2(2ᵏ − J), where J counts zero rectangles optimally. A restricted rank of at least 3ᵏ − 3 forces an ordinary realization at cost at most k.

**Verification.** Lean and written proof. The two mutually dependent gates attain 3ᵏ − 4 for k ≥ 3. The circuit cost comparisons use the written argument.

**Method and credit.** Pjscruggs gave the ordinary rank bound. This work builds on the earlier three-intersection example, Kapre’s sharing result and follow-up comments, and the classical factorization for matrices of intersections. Sarvesh Kapre directed the study. OpenAI Codex contributed to the arguments, formal proofs, programs, checks and preprint.

**In this archive.** [Two ranks from the wiring of a circuit with feedback](<../../solves/sharing-and-feedback-rank/>)

## Sources

- [Star intersection discussion](<https://github.com/open-goat/pequalnp-proofs/discussions/19729>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/42f494b63a744687f6f185ebff46f64856ffc36a/solves/sharing-and-feedback-rank/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/2bdf6417c1af2fd7bd8d86d33fb6eb5462548bf3/solves/sharing-and-feedback-rank>)
- [Earlier sharing theorem](<https://github.com/sarveshkapre/pequalnp-proofs/blob/67ff702514e53dbcc397068ca5c91014a4a9d70e/notes/star-intersection-atlas/sharing-rank/THEOREM.md>)
- [Boolean rank discussion](<https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19919194>)
- [Field rank discussion](<https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19920366>)
- [Previous Lean proofs for sharing](<https://github.com/sarveshkapre/pequalnp-proofs/tree/67ff702514e53dbcc397068ca5c91014a4a9d70e/lean/PEqualNP/SharingRank>)
- [Pjscruggs on the rank bound](<https://github.com/pjscruggs/pequalnp-proofs/blob/7da7d81614b93ea808c11ac27f27136942fec385/notes/star-intersection-atlas/larger-planes.md>)
- [Three-intersection example](<https://github.com/open-goat/pequalnp-proofs/discussions/23239>)
- [Knop, Lovett, McGuire and Yuan, Claim 4.1](<https://arxiv.org/abs/2010.08994>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269267>)
