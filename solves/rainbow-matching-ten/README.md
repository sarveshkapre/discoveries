# Lean proofs for A rainbow perfect matching on ten vertices with eight spanning colors

Sarvesh Kapre · v1.0.0 · December 2026

[Paper and citation](https://sarveshkapre.com/papers/rainbow-matching-ten/) · [Lean software DOI 10.5281/zenodo.25146806](https://doi.org/10.5281/zenodo.25146806) · [Download the proof ZIP](https://zenodo.org/records/25146806/files/rainbow-matching-ten-v1.0.0.zip?download=1)

In a simple graph on ten vertices, suppose each vertex touches an edge of every one of eight colors. Five disjoint edges can then be chosen with five different colors.

Lean verifies a reduction to 42 cases and their contradiction certificates. The result covers ten vertices. The question for general even orders is separate.

[Source problem or prior work](https://mathoverflow.net/q/396913) · Alex Ravsky, MathOverflow 396913.

## Reproduction

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run the following commands. The release build used a clean source directory and a local cache of the pinned dependencies. The log lists the declarations checked with `#print axioms`.

```sh
lake exe cache get
lake build
lake env leanchecker -v Anchor Encoding Enumerate GraphBridge Literal NormalizationData Normalize Origin Permute RainbowTen RankedCNF Reduction Rup SlicedCertificates.Case0_0 SlicedCertificates.Case0_1 SlicedCertificates.Case0_10 SlicedCertificates.Case0_11 SlicedCertificates.Case0_12 SlicedCertificates.Case0_13 SlicedCertificates.Case0_14 SlicedCertificates.Case0_15 SlicedCertificates.Case0_16 SlicedCertificates.Case0_17 SlicedCertificates.Case0_18 SlicedCertificates.Case0_19 SlicedCertificates.Case0_2 SlicedCertificates.Case0_20 SlicedCertificates.Case0_21 SlicedCertificates.Case0_22 SlicedCertificates.Case0_23 SlicedCertificates.Case0_24 SlicedCertificates.Case0_25 SlicedCertificates.Case0_26 SlicedCertificates.Case0_27 SlicedCertificates.Case0_28 SlicedCertificates.Case0_3 SlicedCertificates.Case0_4 SlicedCertificates.Case0_5 SlicedCertificates.Case0_6 SlicedCertificates.Case0_7 SlicedCertificates.Case0_8 SlicedCertificates.Case0_9 SlicedCertificates.Case1_0 SlicedCertificates.Case1_1 SlicedCertificates.Case1_10 SlicedCertificates.Case1_11 SlicedCertificates.Case1_12 SlicedCertificates.Case1_2 SlicedCertificates.Case1_3 SlicedCertificates.Case1_4 SlicedCertificates.Case1_5 SlicedCertificates.Case1_6 SlicedCertificates.Case1_7 SlicedCertificates.Case1_8 SlicedCertificates.Case1_9
```

[Verification log](replay.txt) · [Proof revision](https://github.com/sarveshkapre/discoveries/tree/455bd8e7ad35d92e4be0a9a040e54573e6d30ee2/solves/rainbow-matching-ten)

## Authorship and license

Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript. The original software is available under the [MIT license](LICENSE). External dependencies retain their respective licenses. No priority or peer review is claimed.

## Paper

[Read the paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
