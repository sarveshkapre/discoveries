# Minimal first clauses in pigeonhole RUP proofs

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/0cc0f93aecfd320698fb1d9d4e4d787d855e6a71/solves/pigeonhole-rup) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269002](https://doi.org/10.5281/zenodo.25269002) · [Download the proof ZIP](https://zenodo.org/records/25269002/files/pigeonhole-rup-lean-v1.0.0.zip?download=1)

For m pigeons and n holes with m > n ≥ 3, every minimal first RUP clause other than a collision consists of pinned holes and nested bans. The maximum width is n(n−1)/2. With one extra pigeon, dividing the count by n!(n+1)! gives a limit near 1.66807.

Lean checks the 14- and 16-step traces, the two stopping tests and the width inequalities. The classification and asymptotic count have written proofs. The exact shortest length remains undetermined here.

The short trace recombines two fifteen-step constructions by NlkIas9 and jascal. Mizuho T.’s lower-bound project also uses eleven first-clause classes on this grid. The portable Lean files combine the upstream PEqualNP definitions under Apache 2.0. The two public comparison lists record the mathematical clauses from their credited sources.

[Original question](https://isitsolved.com/conjectures/IIS-N-00006) · [NlkIas9’s 15 steps](https://github.com/open-goat/pequalnp-proofs/pull/124133) · [jascal’s 15 steps](https://github.com/open-goat/pequalnp-proofs/discussions/39203#discussioncomment-20095253) · [PEqualNP definitions](https://github.com/open-goat/pequalnp-proofs/tree/7da7d81614b93ea808c11ac27f27136942fec385/lean/PEqualNP/Defs) · [Mizuho T.’s first-clause classes](https://github.com/zerotume/rup-proof-complexity-research)

## Replay

Run Python 3.10 or later from this directory, with assertions enabled. The second script imports the first. The traces use signed cell numbers in row-major order, starting at one. The empty clause is the last JSON list. Lean stores the run in reverse order. See LICENSE-Apache-2.0 for the definitions adapted in RupDefinitions.lean.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v FirstClause
lake env leanchecker -v Fourteen
lake env leanchecker -v RupDefinitions
lake env leanchecker -v Sixteen
python3 -B -s check.py
python3 -B -s staircases.py
```

## Authorship

Sarvesh Kapre directed this research. OpenAI Codex developed the general enumeration, wrote Lean proofs and checks, ran replays and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
