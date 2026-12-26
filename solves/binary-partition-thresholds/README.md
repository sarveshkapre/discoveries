# Divisibility thresholds for colored binary partitions

[Paper](paper.pdf) · [BibTeX](citation.bib) · [Gawron, Miska and Ulas, Conjecture 5.3](https://doi.org/10.1007/s00605-017-1041-2)

Exactly 137 colors give a maximum of five factors of two. The paper classifies avoidance of powers of two through 512.

Author review and comparison with Żmija (2023) remain pending. No priority claim is made. Some finite Lean checks use native evaluation. The finite test does not give a closed classification for all powers.

[Source](paper.tex) · [Related 2023 paper](https://doi.org/10.1007/s10474-023-01382-y)

Use clean copies with Lean 4.33.1. In [threshold](threshold/) run sh build.sh for the finite test and the maximum-five result. The two Python programs verify.py and verify64.py reproduce the table checks in the appendices. In [blocks](blocks/) run sh check.sh for the higher moduli or sh prefixes.sh for the counting and error formulas. The optional macos argument to the first two full builds precompiles the evaluation modules. For the block estimates the shifted color count must meet the stated divisibility condition. They do not establish bounded discrepancy at an arbitrary slope.

Sarvesh Kapre directed the research. Codex developed the arguments, conducted the literature search, wrote the code and drafted the text.
