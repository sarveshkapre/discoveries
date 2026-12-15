# A divisor convolution for squares of reduced Euler logarithms

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/df64222aeef8b3ac95a1e6ee547f3582fc339426/solves/cubic-euler-comparisons) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25228263](https://doi.org/10.5281/zenodo.25228263) · [Download the proof ZIP](https://zenodo.org/records/25228263/files/cubic-euler-comparisons-lean-v1.0.0.zip?download=1)

A divisor convolution proves a coefficient estimate for squared reduced logarithms at weights two and four, including an odd-denominator variant at weight two. A linear combination of three evaluations rules out the corresponding symmetric polynomial identity at weight six.

Lean verifies all three polynomial identities and the restricted degree-ten obstruction. A separate scan found no failure through index 40,000 at any of the 22 primes from 7 through 97. The excluded prime 5 fails at index 5.

Huard, Ou, Spearman and Williams supply the divisor identity. Rishi Bajaj isolated the reduced-logarithm condition. Lien-Hung Su proved more general Euler-product congruences and Hennyrick supplied a Lean proof for A023871.

[Original question](https://oeis.org/A023871) · [Divisor convolution, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/249.pdf) · [Bajaj’s reduction](https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/EulerProductCubicCartierMoments.md) · [Su’s preprint](https://doi.org/10.5281/zenodo.23696124) · [Hennyrick’s Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/13674)

## Replay

`DivisorProfiles.lean` checks the three polynomial identities and the degree-ten obstruction. The specialization of the divisor identity and the divisibility of the boundary sums are written proofs. `check_profiles.py` evaluates the six terms and each boundary at small inputs. `check_cartier.py` separately tests the unrestricted square-weight case, with 5 included as a control.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v DivisorProfiles
python3 -IB check_profiles.py
python3 -IB check_cartier.py 40000 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97
```

## Authorship

Sarvesh Kapre directed the investigation. OpenAI Codex developed the alternate calculation and helped with the obstruction, Lean proofs, computations and writing. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
