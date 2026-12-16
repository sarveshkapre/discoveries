# Three positive roots in a six-term reduction

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/e12cd51799fdab278e7a54be2d6c4e9b6405c0db/solves/reduced-six-term-roots) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269007](https://doi.org/10.5281/zenodo.25269007) · [Download the proof ZIP](https://zenodo.org/records/25269007/files/reduced-six-term-roots-lean-v1.0.0.zip?download=1)

A six-term reduction has at most three positive roots counting multiplicity whenever a > 2, 12(b − 2) ≥ 11(a − 2) and the offset and scale are positive. Large positive values of the linear coefficient parameter attain three. An example outside the range gives five.

Lean checks a restricted exclusion and Wronskian lemmas. The full multiplicity argument uses a written proof and two exact calculations covering 95 boxes and 12,586 strata.

NathanNT posed the shifted-product question. Hedanbaomi supplied the earlier eight-root construction for the original problem. This study concerns the intermediate six terms.

[Original question](https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex) · [Hedanbaomi’s earlier construction](https://github.com/open-goat/pequalnp-proofs/pull/13871) · [Original eight-root theorem](https://sarveshkapre.com/papers/eight-positive-roots/) · [Source adapted for Lean 4.33.1](https://github.com/sarveshkapre/eight-positive-roots/tree/6d650fe316d1d3160f038f885e4b77d25a7e8c8a)

## Replay

Use Python 3.10 or later with assertions enabled. The weights script loads boxes.py from this directory. The interpolation check reconstructs the signs from the original ratios and a fixed list of paths.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v SignBridge
lake env leanchecker -v SixTerm
python3 -IB witness.py
python3 -IB weights.py
python3 -IB interpolation.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex developed arguments, wrote code, ran the checks and drafted the preprint. The adapted SixTerm.lean uses the [Apache 2.0 license](LICENSE-Apache-2.0). The other original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
