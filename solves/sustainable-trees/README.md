# A common attachment vertex and the limiting proportion of sustainable trees

Preprint 1 • 26 December 2026 • Sarvesh Kapre

[Paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Bencs, van Dijk and Guo, Open Problem 6.3](https://arxiv.org/abs/2610.17078v1)

The limiting proportion is 1 − ρ, about 66.17%, where ρ is Otter’s radius. Almost every tree has one best vertex for all nontrivial connected rooted attachments.

Candidate solution of Open Problem 6.3 from Bencs, van Dijk and Guo, arXiv:2610.17078v1. The earlier Omega Institute public working notes (trureturing issue 20211) give the leaf bijection and positive lower limit. The manuscript proves a common attachment result for all finite connected graphs, the exact limiting fraction and a geometric limit for the number of deletions. Lean checks the block algebra, the integer comparison for walk counts, and the first-return recovery step. It does not verify the complete spectral or counting argument. No claim of peer review or priority.

## Replaying the proof

With elan and Lean 4.33.1 available, fetch the pinned Mathlib revision and run the following in a clean directory. The build can use several gigabytes of disk and memory.

```sh
set -e
lake exe cache get
lake build
for module in TreeLeaf TreeDigits TreePath
do
    lake env leanchecker -v "$module"
done
```

The verification log records the local run against the same pinned Mathlib. Individual project files were compiled with Lean and replayed with leanchecker. Imported Mathlib declarations are trusted. Standard axioms reported by Lean are propext, Classical.choice and Quot.sound. No native decision procedure is required.

## Independent checks

Run from the extracted root. Leave assertions enabled.

```sh
python3 -B checks/free_trees.py
python3 -B checks/root_stars.py
```

Python 3.10+ with assertions enabled. Both scripts use only the standard library. Run python3 free_trees.py 19 and python3 root_stars.py from the checks directory. The full census can take over half an hour on one core. Compare with the included logs. In the main log, principal_tie counts ties at the original radius, distinct from B_n in the paper. The other log directly tests a single new leaf and compares with a large star for selected trees. Its columns give the order, total, ties, unique optima and number of changes found. Tree totals from OEIS A000055 are internal cross-checks.

## Attribution

The accompanying paper identifies earlier work and the use of AI. OpenAI Codex developed the arguments and computational checks and wrote the draft. Nothing in this package certifies priority or independent review.

## Licenses

Manuscript and original illustrations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof and checking code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The licenses of third-party dependencies are unchanged.
