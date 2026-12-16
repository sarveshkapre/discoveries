# Comparing delayed charges under a budget for extra capacity

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/211bd501a95666948102c6ddf3755129bebf8d66/solves/proofbox-accounting) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269005](https://doi.org/10.5281/zenodo.25269005) · [Download the proof ZIP](https://zenodo.org/records/25269005/files/proofbox-accounting-lean-v1.0.0.zip?download=1)

Compare two eligibility policies for delayed charges at the same gate capacities. With a baseline and any finite downward-closed family of capacity increases, the maximum difference is attained by concentrating the increase on the gates of a tight cut. For nondecreasing slot prices a matching calculation gives the optimum on each such set.

Four Lean modules check the serialized accounting model and the comparison under cut and attainment hypotheses. Two Python checks test 31,616 matching optima and 61,000 policy comparisons. The flow construction and the matching argument for prices are written proofs.

The models use classical flow and greedy matching results. Balegas and collaborators give context for escrow accounting. The conclusions depend on the stated transition rules. There is no claim about an implementation in service.

[Numeric invariants](https://arxiv.org/abs/1503.09052) · [Ford and Fulkerson on network flow](https://doi.org/10.4153/CJM-1956-045-5) · [Hannula on set functions](https://doi.org/10.4230/LIPIcs.ICDT.2024.19) · [Edmonds on the greedy algorithm](https://doi.org/10.1007/BF01584082)

## Replay

[ProofBox](ProofBox.lean) proves conservation and the scalar bound. [Reclamation](Reclamation.lean) checks a command history with one old generation and versioned grants. [GateCuts](GateCuts.lean) and [LossComparison](LossComparison.lean) start from abstract cut and rank hypotheses. The scripts require only the Python 3.10+ standard library and assertions. The second script enumerates all affordable choices and compares the answer with the proposed witnesses.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v GateCuts
lake env leanchecker -v LossComparison
lake env leanchecker -v ProofBox
lake env leanchecker -v Reclamation
python3 -IB matching.py
python3 -IB compare.py
```

## Authorship

Sarvesh Kapre is the author. OpenAI ChatGPT and OpenAI Codex contributed to the models, arguments, proofs, code, quantitative comparison and manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
