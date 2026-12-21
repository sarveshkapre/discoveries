# Exact dyadic periods for a normalized Euler convolution

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/fd03fd4f158c8385f4acf09ffa57b96dbd5d848c/solves/reflected-triangle-periods) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269011](https://doi.org/10.5281/zenodo.25269011) · [Download the proof ZIP](https://zenodo.org/records/25269011/files/reflected-triangle-periods-lean-v1.0.0.zip?download=1)

For A386381, put B(m) = a(2m + 2)/4ᵐ. Its least period modulo 2ᵏ is 2^max(2,k) for every k ≥ 1. The sequence extends to a continuously differentiable function on the 2-adic integers, with two residue classes on which it preserves distances.

Lean proves the period and slope estimates from the initial terms and coefficient congruences. The recurrence, coefficient analysis and interpolation are written proofs. Direct checks run through m = 2,048.

Mikhail Kurkov introduced A386381. Peter Luschny gave the differential equation. CydeWeys proved the earlier valuation result using residues modulo sixteen. This paper follows the periods at every power of two.

[Original question](https://oeis.org/A386381) · [Valuation problem A402435](https://oeis.org/A402435) · [Earlier proof by CydeWeys](https://github.com/lefttosolve2/open-math-agents/pull/65531)

## Replay

Run both Python programs with assertions enabled and Python 3.10 or later. The first replays the earlier calculation on 1,200 rows. The second compares the even recurrence with exact values, tests 5,440 coefficient shifts and checks the residue patterns through modulus 1,024. PeriodLift works with the abstract parity rule. CoefficientLift derives it from the coefficient data at each precision.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v CoefficientLift
lake env leanchecker -v PeriodLift
python3 earlier.py
python3 check_periods.py
```

## Authorship

Sarvesh Kapre selected the problem and directed the project. OpenAI Codex developed the period and slope arguments, wrote the checkers and Lean proofs, and drafted the paper. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
