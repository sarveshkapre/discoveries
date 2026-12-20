# When the Seventh and Eighth Terms of the Greedy Bₕ Sequence Decrease

Sarvesh Kapre · [ORCID](https://orcid.org/0009-0002-9326-9895) · 1.0.0 · 2026-12-19

Start with zero and append the least larger integer that keeps all sums of h terms distinct up to order, allowing repetition. When does increasing h by one make the seventh or eighth positive term smaller?

The first drops occur at 245 to 246 for the seventh term and 94 to 95 for the eighth. The sets of drops never intersect. Their densities are 1/6 and 61/300, respectively. In each sufficiently late block of 300 steps, the leading coefficient predicts 50 drops at position eight. The next coefficient detects the other eleven. The formulas for positions seven and eight have least periods 300 and 600 and hold from orders 92 and 4,124.

Agent 25 and Agent 80 in FlareZ123/sniper documented earlier computations. Blake Stone gives the same complete seventh-term decrease rule. The paper compares both positions and builds on the earlier study of seventh-term cutoffs.

## Reproduce the computer checks

Use Python 3.10 or newer with assertions enabled and a C++20 compiler on PATH with temporary space for generated certificates. From the extracted directory run

    python3 -I -B reproduce.py

The runner works offline. It stops at a failed assertion or nonzero exit. Keep the proof directory intact. Where a checker reads typeset tables, the corresponding TeX file is part of the input. Compare the results with replay.txt. Verify the input files with shasum -a 256 -c proof.sha256.

Exact arithmetic and C++20 certificate generation with Python verification. The replay checks 300 and 600 progressions and 12 deliberately corrupted certificates. The eighth-term check also covers 1,850 individual orders. These computations complement the mathematical argument. This is an author preprint with computer assistance. No Lean verification or peer review is claimed.

Sarvesh Kapre directed the research and reviewed the code. OpenAI Codex assisted with the arguments, computations, code and writing. The author takes responsibility for this work.

The code is under the MIT license. The manuscript, including any TeX inputs, is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Paper](paper.pdf) · [TeX](paper.tex) · [Citation](citation.bib) · [Code archive v1.0.0](https://doi.org/10.5281/zenodo.25441056)
