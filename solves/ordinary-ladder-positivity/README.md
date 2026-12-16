# Realizing sink distributions by paths of cliques

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/fd03fd4f158c8385f4acf09ffa57b96dbd5d848c/solves/ordinary-ladder-positivity) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268784](https://doi.org/10.5281/zenodo.25268784) · [Download the proof ZIP](https://zenodo.org/records/25268784/files/ordinary-ladder-positivity-lean-v1.0.0.zip?download=1)

Replace each point of a path by a clique and join neighboring cliques completely. A rational probability polynomial of degree k occurs as the sink law of a uniform acyclic orientation exactly when its roots are simple, one is zero and the rest are negative. Both 2k − 1 and 2k columns work.

Lean checks the rational reconstruction identities and a coloring transfer. The interlacing and graph arguments are written proofs. Direct counts cover 97,629 orientations and the inverse construction passes 3,279 round-trip tests.

The inverse construction uses Wendroff’s interlacing argument and builds on the sink-polynomial literature of Alexandersson and Saud Maia Leite. The ladder application uses Hikita’s positivity theorem. PrimordialAA has a separate Lean submission for A321982.

[Original question](https://oeis.org/A321982) · [Sink polynomials](https://arxiv.org/abs/2610.41502) · [Wendroff on orthogonal polynomials](https://doi.org/10.1090/S0002-9939-1961-0131120-2) · [Hikita’s theorem](https://arxiv.org/abs/2410.12758v2) · [Earlier ladder submission](https://lefttosolve.com/p/oeis-a321982)

## Replay

Use Python 3.10 or later without optimization. The direct checks enumerate acyclic orientations by distinct edge sets, independently of the recurrence. The ladder program prints the column count, support sizes, orientation total and any negative elementary coefficients.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v LadderIdentity
lake env leanchecker -v SinkPaths
python3 inverse.py
python3 controls.py
python3 ladder.py 14
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex developed the inverse construction, wrote the programs and Lean proofs, and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
