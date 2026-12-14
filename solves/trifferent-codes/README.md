# Lean proofs for Two certificates for trifferent codes

Sarvesh Kapre · v1.0.0 · December 2026

[Paper and citation](https://sarveshkapre.com/papers/trifferent-codes/) · [Lean software DOI 10.5281/zenodo.25146878](https://doi.org/10.5281/zenodo.25146878) · [Download the proof ZIP](https://zenodo.org/records/25146878/files/trifferent-codes-v1.0.0.zip?download=1)

A trifferent code separates every three different words in some coordinate using all three symbols. The ordered construction proposed by Amarnani gives 10t words of length 4t + 2 with exactly two occurrences of 2 in each word. A separate unrestricted example gives 30 words at length ten.

The Lean proofs certify both constructions. The length-ten witness gives a lower bound. Its optimality and historical priority are left open.

[Source problem or prior work](https://repository.tudelft.nl/record/uuid:57a405cf-c3f2-4aa2-afd0-7c2840a9c8b6) · N. N. Amarnani, Bounds on Trifferent Codes, Section 6.1.

## Reproduction

Use Lean 4.36.0 with its standard library. From this directory run the following commands. The release build used a clean source directory and a local cache of the pinned dependencies. The log lists the declarations checked with `#print axioms`.

```sh
lean -o ThetaFamily_Verified.olean ThetaFamily_Verified.lean
lean -o Code30.olean Code30.lean
leanchecker -v Code30 ThetaFamily_Verified
```

[Verification log](replay.txt) · [Proof revision](https://github.com/sarveshkapre/discoveries/tree/455bd8e7ad35d92e4be0a9a040e54573e6d30ee2/solves/trifferent-codes)

## Authorship and license

Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript. The original software is available under the [MIT license](LICENSE). External dependencies retain their respective licenses. No priority or peer review is claimed.

## Paper

[Read the paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
