# Lean proofs for Classifying one-step congruences for colored partitions

**Literature update.** Zixuan He’s December 4 abstract announces a finite criterion for the same triples, with a different cutoff. Kapre supplies a uniform endpoint and a checked proof. The earlier manuscript was unavailable, so equivalence and priority remain unresolved. [Comparison and sources](../../PRIORITY.md#uz-c63-prefix)

Sarvesh Kapre · v1.0.0 · December 2026

[Paper and citation](https://sarveshkapre.com/papers/colored-partitions-63/) · [Lean software DOI 10.5281/zenodo.25146727](https://doi.org/10.5281/zenodo.25146727) · [Download the proof ZIP](https://zenodo.org/records/25146727/files/colored-partitions-63-v1.0.0.zip?download=1)

For an odd prime p, positive color parameter m and precision K ≥ 1, the congruence dₘ(pn) ≡ dₘ(n) modulo pᴷ holds for every positive n exactly when it holds through (p − 1)(K − 1). The test depends only on m modulo p to the power K − 1.

Lean verifies the finite criterion and its application to the printed exponent. A separate written formula explains the numerical table in the original paper.

[Source problem or prior work](https://doi.org/10.1007/s11139-020-00256-z) · Ulas and Żmija, Problem 6.3.

## Reproduction

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run the following commands. The release build used a clean source directory and a local cache of the pinned dependencies. The log lists the declarations checked with `#print axioms`.

```sh
lake update
lake exe cache get
lake build
lake env leanchecker -v Audit BinomialDigitFactors Cartier ColoredDigitSections FiniteClassification PolynomialDigitSections RationalDigits Source
python3 -I -B verify.py
```

[Verification log](replay.txt) · [Proof revision](https://github.com/sarveshkapre/discoveries/tree/455bd8e7ad35d92e4be0a9a040e54573e6d30ee2/solves/colored-partitions-63)

## Authorship and license

Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript. The original software is available under the [MIT license](LICENSE). External dependencies retain their respective licenses. No priority or peer review is claimed.

## Paper

[Read the paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
