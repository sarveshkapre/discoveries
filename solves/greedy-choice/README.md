# The Cost of a Greedy Choice in a Bₕ[g] Sequence

Sarvesh Kapre · [ORCID](https://orcid.org/0009-0002-9326-9895) · 1.0.0 · 2026-12-19

Allow at most g unordered representations of each sum of h terms, with repetition. Does choosing the least legal integer each time maximize the sum of 1/(a + 1) over the sequence?

For every fixed g of at least two, the greedy rule loses on arithmetic progressions of orders. On some progressions, increasing the fourth positive term by one can beat every continuation of the greedy prefix. For every odd g of at least three, another family forces every maximizer to increase the fourth term by the integer part of h/g plus one. For orders congruent to −1 modulo g, the required increase stays bounded at g = 6 and grows linearly at g = 8.

The paper uses the companion work on uniform bounds and states which finite calculations belong to each study.

## Reproduce the computer checks

Use Python 3.10 or newer with assertions enabled. From the extracted directory run

    python3 -I -B reproduce.py

The runner works offline. It stops at a failed assertion or nonzero exit. Keep the proof directory intact. Where a checker reads typeset tables, the corresponding TeX file is part of the input. Compare the results with replay.txt. Verify the input files with shasum -a 256 -c proof.sha256.

Four Python programs check finite trials, independently enumerate the fifth terms, certify polytope covers and verify the cuts by integer rank. These computations complement the mathematical argument. This is an author preprint with computer assistance. No Lean verification or peer review is claimed.

Sarvesh Kapre directed the research and reviewed the code. OpenAI Codex assisted with the arguments, computations, code and writing. The author takes responsibility for this work.

The code is under the MIT license. The manuscript, including any TeX inputs, is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Paper](paper.pdf) · [TeX](paper.tex) · [Citation](citation.bib) · [Code archive v1.0.0](https://doi.org/10.5281/zenodo.25441068)
