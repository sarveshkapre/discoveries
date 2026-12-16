# A Gaussian mass cutoff for the root lattice

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/e12cd51799fdab278e7a54be2d6c4e9b6405c0db/solves/tree-packing-theta) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269269](https://doi.org/10.5281/zenodo.25269269) · [Download the proof ZIP](https://zenodo.org/records/25269269/files/tree-packing-theta-lean-v1.0.0.zip?download=1)

For the root lattice of integer vectors with N coordinates summing to zero, the Gaussian mass reaches 3/2 at a rescaled parameter tending to 0.6688795767. A convergent expansion gives the next two terms in 1/N. A tree-packing argument gives a separate bound for weighted graphs.

The series expansion and lattice proofs are written arguments. Lean checks a product remainder and the Bernoulli endpoint. Rational computations bracket five finite cutoffs through N = 100,000.

Bost and Chen proved stability of the root lattice. Letwin, Reis and Rothvoss give the general reverse Minkowski scale. The graph bound uses classical fractional packing and convexity.

[Letwin, Reis and Rothvoss, Theorem 1.7](https://arxiv.org/abs/2610.29238) · [Bost and Chen, Proposition 1.11](https://arxiv.org/abs/1203.0216) · [Chekuri, Quanrud and Xu, Theorem 2.1](https://chekuri.cs.illinois.edu/papers/kcut-revisited-sidma.pdf) · [Wainwright, Jaakkola and Willsky on tree reweighting](https://people.csail.mit.edu/tommi/papers/WaiJaaWil05_Upper.pdf)

## Replay

Run the two standalone Python scripts with assertions enabled under Python 3.10 or later. The first checks cycle energies up to eight in ranks two through six. The second computes rational enclosures for the limiting constants and five finite sizes.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v DistinctIndices
lake env leanchecker -v Endpoint
python3 -IB check_shells.py
python3 -IB cutoff.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex developed arguments, wrote code, ran the checks and drafted the preprint. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
