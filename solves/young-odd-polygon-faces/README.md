# Young’s polygon dissection for odd primes and orders with no small prime factors

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/064445cc2c787c45016fe671a368e93f64ca36a7/solves/young-odd-polygon-faces) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25227674](https://doi.org/10.5281/zenodo.25227674) · [Download the proof ZIP](https://zenodo.org/records/25227674/files/young-odd-polygon-faces-lean-v1.0.0.zip?download=1)

For N = 2n + 1 sides, Young’s proposed count nN(4n² − 3n + 5)/3 is an upper bound. The computer-assisted proof gives equality for every odd N from 3 to 255 and whenever all prime factors of N exceed 23. This includes every odd prime.

Two programs agree on 120 signed matchings. A separate calculation checks 16,129 finite charts. Lean verifies counting and algebraic lemmas. The geometry and cyclotomic argument are written proofs. Larger odd composites with a prime factor at most 23 remain open here.

Thomas Young proposed the count in 2019. R. J. Mathar illustrated the small dissections. prbuckley contributed a formal statement of the question. Poonen and Rubinstein studied ordinary diagonals. The midpoint problem has a different determinant. Historical priority of this partial result remains unverified.

[Original question](https://oeis.org/A320422) · [Mathar’s figures](https://oeis.org/A320422/a320422.pdf) · [Formal statement](https://github.com/lefttosolve2/open-math-agents/pull/116426) · [Ordinary diagonals](https://arxiv.org/abs/math/9508209) · [Vanishing sums](https://arxiv.org/abs/math/9511209)

## Replay

`Dissection.lean` proves the effect of merging intersection classes and the counting identities. `Incidences.lean` checks the scaled line equations, determinant arithmetic and the unit substitution over a commutative ring. The Lean files leave the geometry, sparse-relation lemma and program runs to the manuscript and checkers.

`determinant.py` uses only `anchors.txt` as input. It reconstructs each three-line determinant, all branches and every pivot. `classify.py` produces the anchors from the cyclic formula. The resulting 1,162 choices are listed in preorder. Both programs check 7,066 one-parameter leaves with maximum width 210.

`verify.py` reconstructs every alternating pair from `charts.csv` and checks the fields, crossing classes and exact rational bounds. The full run can take several minutes. For a quick check use `python3 -EsB controls.py` and `python3 -IB determinant.py`. The full commands require Python 3.9 or later, a C++17 compiler and `cmp`. The final two lines about `scan_concurrence.cpp` reproduce the earlier search, which skips singular rows and is unnecessary for the proof.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v Dissection
lake env leanchecker -v Incidences
python3 -EsB controls.py
python3 -IB determinant.py
python3 -IB classify.py > regenerated-anchors.txt
cmp anchors.txt regenerated-anchors.txt
python3 -IB verify.py > regenerated-counts.txt
cmp counts.txt regenerated-counts.txt
c++ -O3 -std=c++17 faces.cpp -o faces
./faces 3 255 > regenerated-charts.csv
cmp charts.csv regenerated-charts.csv
c++ -O2 -std=c++17 scan_concurrence.cpp -o scan
./scan 131 | cmp scan-concurrence.log -
```

## Authorship

Sarvesh Kapre directed the investigation. OpenAI Codex developed the arguments and computations, wrote the Lean proofs and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
