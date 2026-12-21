# Two restrictions on products of prime reciprocal sums

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/e03411be15f5652b0f4019d95c9c7cb767920327/solves/erdos307-reciprocal-primes) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268392](https://doi.org/10.5281/zenodo.25268392) · [Download the proof ZIP](https://zenodo.org/records/25268392/files/erdos307-reciprocal-primes-lean-v1.0.0.zip?download=1)

If two prime reciprocal sums multiply to one and the union contains 60 primes, the 59 smallest already have reciprocal sum greater than two. A separate parity certificate gives a lower bound of 1,414 primes when every prime is odd.

Rust and Python agree on the eight final supports in the bounded case. All fail an exact residue test. Lean proves the algebraic bounds and the all-odd result, which uses eight compiler-backed checks. General existence remains open here.

Barbeau posed the problem. Israel and Rosen gave the disjointness and mass observations. Seva discussed two-cycles, Bado studied congruences, and Bonfioli excluded 59 primes and formalized that bound.

[Erdős problem 307](https://www.erdosproblems.com/307) · [Vico Bonfioli’s 60-prime bound](https://github.com/ElVec1o/erdos307/tree/5dc4cf41412123aea72558b177ee5a4fc8ca343b) · [Idriss Olivier Bado on structural constraints](https://doi.org/10.13140/RG.2.2.32245.54245) · [Israel and Rosen on MathOverflow](https://mathoverflow.net/questions/320838/product-of-sum-of-reciprocals-of-prime-numbers) · [Seva on two-cycles](https://mathoverflow.net/questions/323194/a-recursion-with-a-number-theoretic-function)

## Replay

The Rust and Python enumerators use integer comparisons. Rust indexes residue signatures. Python visits all 534,096,700 admissible supports. Both use standard libraries and work independently. Use a 64-bit Rust compiler and Python 3.11 or later with assertions enabled. The terminal check reconstructs all eight rows without rerunning the search. The odd certificate has its own checker. Check.lean lists axiom dependencies, including eight native decisions for the main odd theorem. The other helper lemmas do not certify an exhaustive search when the smallest 59 already exceed two.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v BinaryModPow
lake env leanchecker -v BinaryModPowWidth
lake env leanchecker -v BitOperationCorrespondence
lake env leanchecker -v CallbackCycleBridge
lake env leanchecker -v CallbackProductDerivative
lake env leanchecker -v Check
lake env leanchecker -v CompletionPairClique
lake env leanchecker -v CompletionPairPeeling
lake env leanchecker -v CrtBlockJoin
lake env leanchecker -v CrtBlockWidth
lake env leanchecker -v Erdos307AllOdd
lake env leanchecker -v MaskBucketDedup
lake env leanchecker -v OmittedPrimeCallback
lake env leanchecker -v PairCrtFormula
lake env leanchecker -v PairCrtWidth
lake env leanchecker -v PairSectorBound
lake env leanchecker -v QuotientDenominatorJacobi
lake env leanchecker -v SevenChoiceJoin
lake env leanchecker -v SingleTailQuartic
rustc -C overflow-checks=yes -O pair_sieve.rs -o pair_sieve
./pair_sieve
python3 -IB direct_scan.py
python3 -IB terminal.py
python3 -IB all_odd_1412.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex contributed derivations, proofs, programs, checks and the draft preprint. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
