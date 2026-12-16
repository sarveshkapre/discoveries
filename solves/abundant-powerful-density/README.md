# A narrow interval for the density of abundant powerful numbers

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Hexagon preprint 2612.01908v1](https://hexagonmath.org/2612.01908v1) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/467ff19a227145f620efb0b513e1ae558952ff79/solves/abundant-powerful-density) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25227751](https://doi.org/10.5281/zenodo.25227751) · [Download the proof ZIP](https://zenodo.org/records/25227751/files/abundant-powerful-density-lean-v1.0.0.zip?download=1)

Among the integers in which every prime factor occurs at least twice, the proportion whose proper divisors sum to more than the number itself tends to a limit d. Two integer calculations place d strictly between 0.50727257 and 0.50728145.

At each prime a bound on all remaining contributions lets the calculation discard states far from the threshold. The two implementations use different series and rounding rules. The written proof handles the probability law and tail estimates. Lean checks the counting argument and an antichain lemma.

Amiram Eldar posed the density question. SudharsanAnimations formalized the statement. JohannesDav’s earlier submission reports an interval within the conjectured range. The interval here has about one hundredth of that width. Existence also follows from classical distribution criteria. Priority of the tighter bound is unverified.

[Original question](https://oeis.org/A363170) · [Earlier proof submission](https://github.com/lefttosolve2/open-math-agents/pull/161300) · [Formal statement](https://github.com/lefttosolve2/open-math-agents/pull/78477) · [Golomb’s parametrization](https://doi.org/10.1080/00029890.1970.11992598) · [Distribution criteria](https://arxiv.org/abs/2002.07475)

## Replay

`Powerful.lean` proves uniqueness and the exact count, `Asymptotic.lean` the counting limit and the limiting weight at each squarefree factor, and `Antichain.lean` a finite bound used for continuity. The full density calculation is computer-assisted.

The arithmetic checks need Python 3.9 or later and a C++20 compiler with unsigned 128-bit integers. Run from this directory. Use Python with assertions enabled. The last horizon requires roughly 1 GiB of memory for the second calculation. Compare each final line with `replay.txt`. Both implementations work from fresh weights. Generate the input tables yourself because the C++ programs assume the supplied probabilities are correct.

`check.py` verifies the finite counts and compares the earlier 20,000 cutoff with the endpoints reported in PR 161300. The control tests include strict containment of each new enclosure and rejection of shifted or reversed bounds. The last three commands reproduce the original local baseline.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v Antichain
lake env leanchecker -v Asymptotic
lake env leanchecker -v Powerful
python3 -IB check.py
python3 -EsB bounds_tests.py
c++ -std=c++20 -O3 bands.cpp -o bands
c++ -std=c++20 -O3 incoming.cpp -o incoming
for L in 900000 9000000 90000000; do
  python3 -EsB bands.py "$L" forward.txt
  ./bands forward.txt
  python3 -IB incoming.py "$L" reverse.txt
  ./incoming reverse.txt
done
python3 -IB certificate.py weights.txt
c++ -std=c++20 -O3 certified_dp.cpp -o baseline
./baseline weights.txt
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex developed the arguments and computations, wrote the Lean proofs and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
