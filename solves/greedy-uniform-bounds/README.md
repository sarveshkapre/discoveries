# Uniform Bounds and the First Oscillation in Greedy Bₕ[g] Sequences

Sarvesh Kapre · [ORCID](https://orcid.org/0009-0002-9326-9895) · 1.0.0 · 2026-12-19

Grow a sequence from zero by taking the least larger integer that allows at most g representations of each sum of h terms. Ignore order and allow repeated terms. As h increases, when does the sixth positive term divided by h⁵ converge?

The normalized sixth term converges exactly for g equal to 1, 2, 3, 8, 10, 11 or 20. At every other positive multiplicity there are two distinct subsequential limits. At any fixed position, one polynomial for each residue class eventually describes the terms. A common period grows at most linearly in g and the starting threshold at most quadratically. The fourth term already requires both orders of growth.

The paper relates the multiplicity bounds to earlier formulas of Nathanson and O’Bryant and to earlier computations for sums with unique representations.

## Reproduce the computer checks

Use Python 3.10 or newer with assertions enabled and a C++20 compiler on PATH with temporary space for generated certificates. From the extracted directory run

    python3 -I -B reproduce.py

The runner works offline. It stops at a failed assertion or nonzero exit. Keep the proof directory intact. Where a checker reads typeset tables, the corresponding TeX file is part of the input. Compare the results with replay.txt. Verify the input files with shasum -a 256 -c proof.sha256.

Python exact arithmetic and C++20 enumeration check collision transfers, residue classes, heights and bounds. The general argument is in the manuscript. These computations complement the mathematical argument. This is an author preprint with computer assistance. No Lean verification or peer review is claimed.

Sarvesh Kapre directed the research and reviewed the code. OpenAI Codex assisted with the arguments, computations, code and writing. The author takes responsibility for this work.

The code is under the MIT license. The manuscript, including any TeX inputs, is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Paper](paper.pdf) · [TeX](paper.tex) · [Citation](citation.bib) · [Code archive v1.0.0](https://doi.org/10.5281/zenodo.25441066)
