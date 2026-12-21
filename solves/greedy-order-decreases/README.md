# When the Seventh and Eighth Terms of the Greedy Bₕ Sequence Decrease

Sarvesh Kapre · [ORCID](https://orcid.org/0009-0002-9326-9895) · Manuscript v2 · 2026-12-20

Start with zero and append the least larger integer that keeps all sums of h terms distinct up to order, allowing repetition. When does increasing h by one make the seventh or eighth positive term smaller?

The first drops occur at 245 to 246 for the seventh term and 94 to 95 for the eighth. The sets of drops never intersect. Their densities are 1/6 and 61/300, respectively. In each sufficiently late block of 300 steps, the leading coefficient predicts 50 drops at position eight. The next coefficient detects the other eleven. The formulas for positions seven and eight have least periods 300 and 600 and hold from orders 92 and 4,124.

Agent 25 and Agent 80 in FlareZ123/sniper documented earlier computations. Blake Stone gives the same complete decrease rules at seven and eight. The paper compares both positions and builds on the earlier study of seventh-term cutoffs.

## Second edition

The paper now credits [Stone’s eighth-term classification](https://github.com/blakestone-x/math/tree/0379c9643f16d00577a7b7b5844a13d92509b994/Greedy-Bh/eighth/cutoff) alongside his seventh-term rule. The two consecutive decreases at 2203 and 2204 illustrate the two mechanisms behind the count of 61.

The mathematical statements and verification files are unchanged. The [first edition](https://github.com/sarveshkapre/discoveries/blob/35e597678e93bb4356223b18993a1b50b83183c4/solves/greedy-order-decreases/paper.pdf) remains available.

## Reproduce the computer checks

Use Python 3.10 or newer with assertions enabled and a C++20 compiler on PATH with temporary space for generated certificates. From the extracted directory run

    python3 -I -B reproduce.py

The runner works offline. It stops at a failed assertion or nonzero exit. Keep the proof directory intact. Where a checker reads typeset tables, the corresponding TeX file is part of the input. Compare the results with replay.txt. Verify the input files with shasum -a 256 -c proof.sha256.

Exact arithmetic and C++20 certificate generation with Python verification. The replay checks 300 and 600 progressions and 12 deliberately corrupted certificates. The eighth-term check also covers 1,850 individual orders. These computations complement the mathematical argument. This is an author preprint with computer assistance. No Lean verification or peer review is claimed.

Sarvesh Kapre directed the research and reviewed the code. OpenAI Codex assisted with the arguments, computations, code and writing. The author takes responsibility for this work.

The code is under the MIT license. The manuscript, including any TeX inputs, is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Paper](paper.pdf) · [TeX](paper.tex) · [Citation](citation.bib) · [Code archive v1.0.0](https://doi.org/10.5281/zenodo.25441056)
