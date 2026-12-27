# Periodic recurrences for Cloitre’s floor equation

**Literature update.** Hu Tianze’s December 7 proof gives periodic rational order two. In §3, any two distinct admissible Pell vectors are independent. Taking lags 1 and r gives the prescribed recurrence, and independence from lag 1 forces a nonzero coefficient at lag r. This last step is an inference from Hu’s proof. [Comparison and sources](../../PRIORITY.md#oeis-a081097-recurrence)

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Lean source at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/6b997fafe0057f19cc8f2349dac6f2498e7f29c1/solves/cloitre-floor-recurrences) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25160026](https://doi.org/10.5281/zenodo.25160026) · [Download the proof ZIP](https://zenodo.org/records/25160026/files/cloitre-floor-recurrences-lean-v1.0.0.zip?download=1)

Cloitre’s equation contains two floor operations. Its positive solutions split into two possible Pell norm classes. For each nonsquare integer m ≥ 2, one period works for affine recurrences of every prescribed order r ≥ 2, including r = m.

Lean checks the increasing enumeration, the periodic rational coefficients and the nonzero coefficient on the oldest term. The order is prescribed. Minimality is a separate question.

Benoit Cloitre posed the question. The earlier formal proof by caa1982 treats the explicit formulas for m = 5. Here the coefficients are rational and periodic in the index.

[Source question](https://oeis.org/A081097) · [Fixed case m = 5 by caa1982](https://github.com/lefttosolve2/open-math-agents/pull/76426)

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The verification run compiled the modules in dependency order in a clean directory with the pinned libraries. The commands below use Lake to reproduce the build. Each kernel check runs separately to limit peak memory.

```sh
lake exe cache get
lake build
lake env leanchecker -v Enumeration
lake env leanchecker -v FloorPell
lake env leanchecker -v OrbitBlocks
lake env leanchecker -v OrbitPoints
lake env leanchecker -v Recurrence
python3 -I -B verify.py
```

## Authorship

Sarvesh Kapre directed this study. OpenAI Codex assisted with the mathematics, wrote the formal proofs and code, and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
