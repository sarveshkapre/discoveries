# Consecutive coefficient ratios for a family of composition series

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Lean source at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/6b997fafe0057f19cc8f2349dac6f2498e7f29c1/solves/composition-coefficient-ratios) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25160767](https://doi.org/10.5281/zenodo.25160767) · [Download the proof ZIP](https://zenodo.org/records/25160767/files/composition-coefficient-ratios-lean-v1.0.0.zip?download=1)

The limit for Hanna’s sequence A251572 is the golden ratio. More generally, for positive α and β, the substitution αx² + βx³ gives limit 1/r when αr + βr² = 1 and r lies strictly between zero and one.

The same proof gives 2 for A251581 and 1 + √2 for A251582. All three limits already occur in the Lean file for A251582. This paper presents the common argument.

Paul D. Hanna posed the three questions. Sarvesh Kapre’s A251582 proof includes the general ratio theorem and all three specializations. CydeWeys used the general argument in the merged A251581 proof.

[Source question](https://oeis.org/A251572) · [Original merged Lean source](https://github.com/sarveshkapre/discoveries/blob/36fce47b162c1f61bff3175b97463a39faca16cd/community/left-to-solve/49090/oeis-a251582.lean#L985-L1059) · [Kapre’s A251582 proof](https://github.com/lefttosolve2/open-math-agents/pull/49090) · [A251581 proof by CydeWeys](https://github.com/lefttosolve2/open-math-agents/pull/66455)

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The verification run compiled the modules in dependency order in a clean directory with the pinned libraries. The commands below use Lake to reproduce the build. Each kernel check runs separately to limit peak memory.

```sh
lake exe cache get
lake build
lake env leanchecker -v AxiomChecks
lake env leanchecker -v CompositionBounds
lake env leanchecker -v CompositionComparison
lake env leanchecker -v CompositionKernels
lake env leanchecker -v CompositionNear
lake env leanchecker -v CompositionOEIS
lake env leanchecker -v CompositionRatios
lake env leanchecker -v CompositionRenewal
lake env leanchecker -v CompositionSeries
lake env leanchecker -v CompositionTails
```

## Authorship

Sarvesh Kapre directed this study. OpenAI Codex assisted with the mathematics, wrote the formal proofs and code, and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
