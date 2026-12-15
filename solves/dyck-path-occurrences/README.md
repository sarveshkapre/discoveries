# Counting UDUUDU in Dyck paths with ordered forests

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/5ae691366a525e9784149cd5d404ad72cecd915e/solves/dyck-path-occurrences) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25227823](https://doi.org/10.5281/zenodo.25227823) · [Download the proof ZIP](https://zenodo.org/records/25227823/files/dyck-path-occurrences-lean-v1.0.0.zip?download=1)

For every fixed k, the number of Dyck paths of semilength n containing exactly k occurrences of UDUUDU grows like c₀ λᵏ dⁿ n^(k−3/2) / k!, where d is about 3.882159. A pair of adjacent trees detects each occurrence.

Lean verifies that the two counting equations agree after a change of variable. Two independent calculations give identical counts through semilength 60. The analytic argument for all fixed k is a written proof.

Alois P. Heinz submitted the array and Václav Kotešovec conjectured the asymptotics. Peter Master with OpenAI Codex gave a public cluster proof including the leading constants. The forest calculation recovers that result by a different route.

[Original question](https://oeis.org/A243366) · [Peter Master’s proof](https://github.com/pmaster/math-notes/blob/40f67028fee955ac3222a2611a90af3b71f42087/notes/dyck-paths-uduudu/README.md) · [General results on marked paths](https://doi.org/10.1007/s00453-019-00623-3)

## Replay

`DyckAlgebra.lean` checks elimination and the avoidance discriminant, its reciprocal polynomial and isolating signs. `Comparison.lean` compares the resulting cubic with the earlier cluster equation. The complex analysis and combinatorial interpretation are in the paper. The independent Python calculation tracks the five previous steps and compares every row with the cubic.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v Comparison
lake env leanchecker -v DyckAlgebra
python3 -IB verify.py --bound 60
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex developed arguments, wrote the Lean proofs and verification code and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
