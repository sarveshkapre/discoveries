# How many collision axioms must resolution reuse?

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/0cc0f93aecfd320698fb1d9d4e4d787d855e6a71/solves/pigeonhole-resolution) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268907](https://doi.org/10.5281/zenodo.25268907) · [Download the proof ZIP](https://zenodo.org/records/25268907/files/pigeonhole-resolution-lean-v1.0.0.zip?download=1)

In any non-tautological DAG-resolution refutation for n+1 pigeons and n ≥ 4 holes, every five rows and four columns contain a repeated collision input. Counting five-cliques gives a lower bound of 1/4 − O(1/n) on the fraction of distinct collision inputs used at least twice.

Lean checks the local countermodel, capacity arithmetic and density implication under the stated hypotheses. The proof of the covering property and the schedule count are written arguments. The 130-line question remains open here.

The graph estimate uses the Moon–Moser inequality. Haken proved exponential total size lower bounds. For five pigeons, flixen5 supplied the earlier 110-line lower bound and Solareyon supplied the 156-line control.

[Original question](https://github.com/open-goat/pequalnp-proofs/pull/22485) · [Haken on total proof size](https://doi.org/10.1016/0304-3975(85)90144-6) · [Moon–Moser inequality, Theorem 4](https://www.math.toronto.edu/swastik/courses/rutgers/graphtheory-F11/hom-inequalities.pdf) · [Solareyon’s 156-line certificate](https://gist.github.com/Solareyon/ce9f7f4e0c270c5b0e0fa3613bf4f46e/60400caed34b56d281cf841007ca05ae0e44c9be)

## Replay

Use Python 3.10 or later with assertions enabled. The first three scripts are self-contained. For the final two checks save the linked Solareyon certificate.json as solareyon-156.json in this directory. Compare its SHA-256 with the digest in replay.txt first. The third-party control is linked separately.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v CollisionStep
lake env leanchecker -v ReuseDensity
python3 -I -B check_single_use.py
python3 -I -B replay.py
python3 -I -B orders.py
python3 -I -B check_trace.py solareyon-156.json
python3 -I -B check_capacity.py
```

## Authorship

Sarvesh Kapre directed this study. OpenAI Codex developed the proofs, wrote the Lean and Python files, ran checks and drafted the preprint. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
