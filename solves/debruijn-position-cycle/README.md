# Single-cycle position maps of binary de Bruijn words at orders 25 to 32

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/ee4fab56179b8a9608046deba53344b207512499/solves/debruijn-position-cycle) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268191](https://doi.org/10.5281/zenodo.25268191) · [Download the proof ZIP](https://zenodo.org/records/25268191/files/debruijn-position-cycle-lean-v1.0.0.zip?download=1)

For each order from 25 through 32, a cyclic binary word gives a single cycle when each window is read as the next position. Eight exception lists totalling 70,247 bytes specify the words. The largest orbit visits 4,294,967,296 positions.

Two checks agree on every order. Lean proves that the first return suffices, derives the overlap rule and checks an order-three example. The eight large orbits are computations outside Lean.

Noah Weninger, Timothy Christopher Miller and Bailey Parrish posed the problem in OEIS A395616 and reported verification through order 24. The entry by esracummings31-blip records the Lean statement. All-order existence and the counting asymptotic are open here.

[Original question](https://oeis.org/A395616) · [Registered problem](https://github.com/lefttosolve2/open-math-agents/pull/22653)

## Replay

Compile with Clang or GCC in C++17 mode. Use Python 3.11 or newer. The controls check small cases and an order-25 round trip. The last command expands all eight words, using about 1 GiB of disk and, for the bitmap check, about 1 GiB of memory. To try just the largest, use order 32. To use the smaller checker alone, omit --bitmap. The decoder refuses to overwrite existing outputs. Use --reuse to verify copies already present.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. The replay lists the declarations and trust assumptions. For a fresh copy, run the following commands in this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v Example
lake env leanchecker -v FirstReturn
lake env leanchecker -v PositionCycle
clang++ -O3 -std=c++17 witness.cpp -o compact
clang++ -O3 -std=c++17 -pthread orbit.cpp -o orbit
clang++ -O3 -std=c++17 -pthread verify_segmented.cpp -o segmented
clang++ -O3 -std=c++17 verify.cpp -o serial
python3 -IB controls.py
python3 -IB reproduce.py 25 26 27 28 29 30 31 32 --workers 3 --bitmap
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex assisted with the construction, wrote the programs and formal proofs, and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
