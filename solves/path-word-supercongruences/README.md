# Sharp divisibility for shifted coefficients of a path determinant

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/24e49f9cb80453fe7d2f4c9a442fe85c9df0dc7e/solves/path-word-supercongruences) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268899](https://doi.org/10.5281/zenodo.25268899) · [Download the proof ZIP](https://zenodo.org/records/25268899/files/path-word-supercongruences-lean-v1.0.0.zip?download=1)

In the reciprocal determinant of a path with loops, shift selected indices down by one. A run of length 2 modulo 3 is singular. Link successive singular runs across a single unshifted site. A chain of b such runs contributes exactly b − ⌊b/p⌋ to the minimum p-adic valuation over positive multiplicity vectors. The contributions add over chains.

Lean verifies the chain estimate from local hypotheses, the forced digit and an unshifted tower. The sharp examples, matrix estimates and relative cubic congruence for each supported block are proved on paper. Exact checks cover 3,832 short witnesses and 42 longer cases.

The paper builds on Peter Bala’s question and Bajaj’s determinant reduction. Olivier Roland used an order-three operator for a fixed-modulus result. Sudharsan Rajendiran formalized the statement and Incrediblez7 gave a last-departure reduction. The public proof by @antanairesis covers all levels for supported monomials and arbitrary multiplicities. The valuation minimum here treats the singular patterns outside that support.

[Original question](https://oeis.org/A331562) · [General supported theorem by @antanairesis](https://github.com/lefttosolve2/open-math-agents/blob/a927c766fca0c4eb0cf215e133b25ef7815a20d9/proofs/oeis-a331562.lean) · [Bajaj’s reduction](https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/A331562UniformRationalDiagonal.md) · [Roland’s fixed-modulus result](https://github.com/lefttosolve2/open-math-agents/issues/82750) · [Statement by Rajendiran](https://github.com/lefttosolve2/open-math-agents/pull/59311) · [Last departures](https://github.com/lefttosolve2/open-math-agents/pull/178092) · [Straub, Lemma 5.1](https://arminstraub.com/downloads/pub/multivariateapery.pdf)

## Replay

Start with `singular.py` for the exact examples and `SingularRuns.lean` for the chain inequality. The Python scripts require only the standard library. `verify_shifts.py` checks the ten projections, selected chains, negative controls and ordered products. `check.py` computes word counts and a local counterexample. `notes.md` explains the auxiliary transfer used in `verify.py` and `certify.py`. The C++20 check groups the three phases before multiplication and reproduces all three archived levels at 5. A slower alternative at level three is `python3 certify.py --level 3 5`.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v CartierBox
lake env leanchecker -v EndpointContraction
lake env leanchecker -v HarmonicBlocks
lake env leanchecker -v PathBinomial
lake env leanchecker -v PathDenominator
lake env leanchecker -v PathMultinomial
lake env leanchecker -v PathProducts
lake env leanchecker -v PathUnitSums
lake env leanchecker -v PrimeBoundary
lake env leanchecker -v PrimeLocal
lake env leanchecker -v ScalingIdentities
lake env leanchecker -v ShiftResidue
lake env leanchecker -v SingularRuns
lake env leanchecker -v TernaryBlocks
lake env leanchecker -v TernaryProducts
lake env leanchecker -v TernarySeries
lake env leanchecker -v TernaryValuation
lake env leanchecker -v UnitCut
lake env leanchecker -v UnitProducts
lake env leanchecker -v UnitShell
python3 singular.py
python3 check.py
python3 verify_shifts.py
python3 verify.py
python3 certify.py 5 7 11 13 17 19 23 29
python3 certify.py --level 2 5 7 11 13
c++ -std=c++20 -O3 transfer5.cpp -o transfer5
./transfer5
```

## Authorship

Sarvesh Kapre directed the project. OpenAI Codex developed the arguments, including the singular-run bound and witnesses, wrote the Lean and numerical checks, reviewed related results and drafted the paper. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
