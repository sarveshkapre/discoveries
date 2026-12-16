# Well-mixing permutations and pairs of Latin squares

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/5ae691366a525e9784149cd5d404ad72cecd915e/solves/well-mixing-permutations) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25228007](https://doi.org/10.5281/zenodo.25228007) · [Download the proof ZIP](https://zenodo.org/records/25228007/files/well-mixing-permutations-lean-v1.0.0.zip?download=1)

A well-mixing permutation is equivalent to a pair of orthogonal Latin squares under independent relabeling and two swaps. For odd prime p, the family (x + y, x + ry) has exactly (p−1)/2 classes. The slopes r and 1/r give the same class.

Lean checks the inverse conditions, the allowed relabelings and the classification within the prime-field family. Direct enumeration verifies orders two through five. At order eleven the family gives five examples and leaves the total open here.

Joseph Van Name asked the counting question. Judith Egan and Ian M. Wanless tabulated the small orders. Marcus Buffett supplied a formal statement for orders zero to three. The prime-field family gives a lower bound for general prime orders. Its historical priority has not been established.

[Original question](https://mathoverflow.net/questions/454973) · [Egan and Wanless, Table 6](https://arxiv.org/abs/1406.3681) · [Formal statement by Marcus Buffett](https://github.com/lefttosolve2/open-math-agents/pull/151361) · [Scope discussion](https://github.com/lefttosolve2/open-math-agents/issues/271786)

## Replay

`Coordinates.lean` gives the definitions. `LatinBridge.lean` and `PrimeMix.lean` verify the equivalence and slope classification. The enumeration uses only the Python standard library. It includes both possible interchanges and checks both inverse coordinates along rows and columns.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v Coordinates
lake env leanchecker -v LatinBridge
lake env leanchecker -v PrimeMix
python3 -IB enumerate_small.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex developed arguments, wrote the Lean proofs and verification code and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
