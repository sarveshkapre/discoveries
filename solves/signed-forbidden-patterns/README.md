# Lean proofs for A finite equivalence test for signed forbidden patterns

Sarvesh Kapre · v1.0.0 · December 2026

[Paper and citation](https://sarveshkapre.com/papers/signed-forbidden-patterns/) · [Lean software DOI 10.5281/zenodo.25146840](https://doi.org/10.5281/zenodo.25146840) · [Download the proof ZIP](https://zenodo.org/records/25146840/files/signed-forbidden-patterns-v1.0.0.zip?download=1)

A signed pattern can require an edge, forbid it or leave it unspecified. Two finite lists have the same avoidance class on arbitrary simple graphs exactly when they agree on graphs up to the largest pattern size.

Lean checks the finite test and a two-vertex example where the generalized deletion rule leads to two different irreducible lists.

[Source problem or prior work](https://mathoverflow.net/q/514947) · bailandiMO, MathOverflow 514947.

## Reproduction

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run the following commands. The release build used a clean source directory and a local cache of the pinned dependencies. The log lists the declarations checked with `#print axioms`.

```sh
lake exe cache get
lake build
lake env leanchecker -v ForbiddenPatterns
```

[Verification log](replay.txt) · [Proof revision](https://github.com/sarveshkapre/discoveries/tree/455bd8e7ad35d92e4be0a9a040e54573e6d30ee2/solves/signed-forbidden-patterns)

## Authorship and license

Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript. The original software is available under the [MIT license](LICENSE). External dependencies retain their respective licenses. No priority or peer review is claimed.

## Paper

[Read the paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
