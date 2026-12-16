# A balance criterion for binomial digit descent

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/df64222aeef8b3ac95a1e6ee547f3582fc339426/solves/apery-companion-descent) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25228229](https://doi.org/10.5281/zenodo.25228229) · [Download the proof ZIP](https://zenodo.org/records/25228229/files/apery-companion-descent-lean-v1.0.0.zip?download=1)

For a family of products of five binomial factors and an odd prime p dividing N, two entries decide whether every term obeys digit descent modulo p²ʳ, where r is the exponent of p in N. One exponent must be at least two, and the other four must balance modulo pʳ.

Direct integer tests matched all 11,620 predictions across 28 scales. Lean checks the product algebra. The harmonic divisibility and the connection to the binomial row are proved in the text.

Peter Bala posed the A376466 congruences. Rishi Bajaj proved the ordinary one and gave the shifted counterexample. The balance criterion recovers his digit lemma by combining the factors before expanding them.

[Original question](https://oeis.org/A376466) · [Bajaj’s proof of the ordinary tower](https://github.com/rbajaj5/a183068-supercongruence/blob/a1fb5ba98798d258d669a18dcc11bc4e4b425f69/related-results/A376466OrdinaryTower.md) · [Bajaj’s shifted counterexample](https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/A376AperyCompanionReduction.md)

## Replay

`CombinedProduct.lean` checks linearization, correction absorption and collection in a commutative ring where N² vanishes. `Balance.lean` checks the balance test and the algebraic steps for arbitrary exponents. The interval lemma and factorization of the actual binomials are written proofs. `check_balance.py` compares the predicted outcome with entrywise computations through k = N + 1. `check_terms.py` checks three row formulas and each specialized summand. The final two commands reproduce the 28 modular tower tests.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v Balance
lake env leanchecker -v CombinedProduct
python3 -IB check_balance.py
python3 -IB check_terms.py
for p in 5 7 11; do for r in 1 2 3 4; do python3 -IB check.py "$p" "$r" 1 2; done; done
for p in 5 7; do python3 -IB check.py "$p" 5 1 2; done
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex developed the combined-product method and the exponent criterion, wrote formal and numerical checks and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
