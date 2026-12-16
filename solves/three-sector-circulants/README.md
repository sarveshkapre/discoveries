# Lean proofs for Sharp orders for three-quarters circulant digraphs

Sarvesh Kapre · v1.0.0 · December 2026

[Paper and citation](https://sarveshkapre.com/papers/three-sector-circulants/) · [Hexagon preprint 2612.02286v1](https://hexagonmath.org/2612.02286v1) · [Lean software DOI 10.5281/zenodo.25146625](https://doi.org/10.5281/zenodo.25146625) · [Download the proof ZIP](https://zenodo.org/records/25146625/files/three-sector-circulants-v1.0.0.zip?download=1)

Start at zero on a cyclic group and allow two integer steps. A walk may use either step backwards, provided both coefficients are never negative together. At radius k ≥ 1, the largest group one can cover has order ⌊(9k² + 22k + 9)/8⌋.

Lean verifies the maximum for every radius and the proposed even-radius generators. The classification of all maximizing pairs has a written proof. An independent program checked the exact radii of 1,875 pairs through k = 1,500.

[Source problem or prior work](https://arxiv.org/abs/2609.33718) · Dalfó, Fiol and Reyes, Conjecture 2.3.

## Reproduction

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run the following commands. The release build used a clean source directory and a local cache of the pinned dependencies. The log lists the declarations checked with `#print axioms`.

```sh
lake exe cache get
lake build
lake env leanchecker -v EvenConstruction RectangleUpper SectorFinal SectorUpper
python3 -I -B verify_family.py
```

[Verification log](replay.txt) · [Proof revision](https://github.com/sarveshkapre/discoveries/tree/455bd8e7ad35d92e4be0a9a040e54573e6d30ee2/solves/three-sector-circulants)

## Authorship and license

Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript. The original software is available under the [MIT license](LICENSE). External dependencies retain their respective licenses. No priority or peer review is claimed.

## Paper

[Read the paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
