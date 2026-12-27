# Equilateral triangles on integer spheres up to cubic symmetry

**Literature update.** Chandler and Ionascu give the possible radii. Oktar proves divisibility by eight. Li Jiacun and Kapre both date their papers December 26. Li’s archived p. 3 gives the same sum with P(d) = 8g(d) for odd d and r = 6h. The DOI timestamps alone do not order public proofs. Kapre also counts symmetry classes. [Comparison and sources](../../PRIORITY.md#lattice-triangles)

Preprint 1 • 26 December 2026 • Sarvesh Kapre

[Paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25661841) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.equilateral-triangles-integer-spheres) · [M. Elgamal, OEIS A401850](https://oeis.org/A401850)

A divisor formula counts the triangles for every n. It gives the primitive count and the number up to signed coordinate permutations, with two symmetry corrections. Earlier work already implied which radii occur.

The mathematical proof is in the paper. The C++ test lists every triangle in each shell independently and reduces it under every signed permutation. It uses no parametrization to identify the solutions. The resulting arithmetic and orbit counts agree for 1 through 5,000.

## Independent checks

Run from the extracted root. Leave assertions enabled.

```sh
c++ -O3 -std=c++17 checks/sphere.cpp -o check && ./check 5000
```

Run in a scratch directory. Keep compiler assertions enabled.

## Attribution

The accompanying paper identifies earlier work and the use of AI. OpenAI Codex developed the arguments and computational checks and wrote the draft. Nothing in this package certifies priority or independent review.

## Licenses

Manuscript and original illustrations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof and checking code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The licenses of third-party dependencies are unchanged.
