# Divisibility thresholds for colored binary partitions

[Paper, 27 December](paper.pdf) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.colored-binary-partitions-divisibility-thresholds) · [First edition](https://sarveshkapre.com/papers/binary-partition-thresholds/binary-partition-thresholds-v1.0.0.pdf) · [BibTeX](citation.bib) · [Gawron, Miska and Ulas, Conjecture 5.3](https://doi.org/10.1007/s00605-017-1041-2)

With 137 colors, the first count divisible by 32 occurs at index 274, and none is divisible by 64. Only 137 colors give this maximum of five factors of two.

A full comparison with Żmija (2023) remains open. We make no priority claim. Full author review is pending. Some finite Lean checks use native evaluation. The explicit classifications stop at 512.

[Source](paper.tex) · [Proof guide and independent checks](verification.md) · [Related 2023 paper](https://doi.org/10.1007/s10474-023-01382-y)

Use clean copies with Lean 4.33.1. In [threshold](threshold/) run sh build.sh for the finite test and the maximum-five result. The two Python programs verify.py and verify64.py reproduce the table checks in the appendices. In [blocks](blocks/) run sh check.sh for the higher moduli or sh prefixes.sh for the counting and error formulas. The optional macos argument to the first two full builds precompiles the evaluation modules. For the block estimates the shifted color count must meet the stated divisibility condition. They do not establish bounded discrepancy at an arbitrary slope.

Sarvesh Kapre directed the research and approved release. OpenAI Codex searched the literature, developed the arguments, wrote and ran the code, and drafted the paper.
