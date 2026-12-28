# Optimal Weak Privacy for Quadratic Zero-Sum Sharing over Square Alphabets

Sarvesh Kapre · 27 December 2026 · Author preprint

[Paper](paper.pdf) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.quadratic-zero-sum-weak-privacy) · [LaTeX](square-privacy.tex) · [Proofs and replay instructions](anc/README.md) · [BibTeX](citation.bib)

If two shares are missing, how similar can the probabilities of every observation be under the two possible secrets?

For a bit shared among $n$ participants, any $n-1$ can reconstruct it. Fix an observation by $n-2$ participants. Divide the smaller conditional probability of that observation by the larger, ignoring views that cannot occur. One means the probabilities agree. The guarantee must hold for every view and every population size.

For $q=r^2$ symbols, with $r$ an odd prime power, the greatest such guarantee is $(r-1)^2/(r^2+1)$ for uniform zero-sum rows labeled by the sum of a planar quadratic map followed by a binary test. The map and test may vary with the population. A single pair also attains the bound.

On nine symbols, the best guarantee for uniform quadratic zero-sum sharing is 2/5. Of the six grids that attain it in the limit for ordinary squaring, only two work at every size. [Figure checks](anc/verification/grids.txt) show why identical completion counts can give different ratios. The class totals enter the denominators.

## Scope and prior work

[Bogdanov and Chen](https://doi.org/10.1007/978-3-032-43588-0_2) supplied the zero-sum construction for ordinary squaring and the five-symbol result. This paper optimizes the conditional ratio for the specified family. Other anonymous dealers remain outside the theorem. Section 8 credits the earlier graph results. No claim of historical priority follows from a formal check.

## Verification

Theorem 1 uses [exact_optimum and fixed_dealer](anc/proof/Exact.lean). Theorem 4 uses [classify](anc/proof/Classification.lean). [The recorded replay](anc/verification/replay.txt) covers sixteen Lean modules, 36 named statements and 28,008 declarations checked by Nanoda. The convergence of the construction’s best ratio and the grid classification have written arguments. The [enumeration](anc/verification/audit.py) is separate from the formal proof.

Sarvesh Kapre directed the project. OpenAI Codex developed the analysis, formal proofs, checks and manuscript.
