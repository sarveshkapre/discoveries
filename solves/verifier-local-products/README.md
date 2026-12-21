# Adaptive search for local witnesses at equal query budgets

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/31149437731714de308924ff0d0a117ea309107b/solves/verifier-local-products) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269420](https://doi.org/10.5281/zenodo.25269420) · [Download the proof ZIP](https://zenodo.org/records/25269420/files/verifier-local-products-lean-v1.0.0.zip?download=1)

A classical search reads independent coordinates and chooses local tests with disjoint supports. Their expected product is at most exp(P/e) times the product of the best individual expectations at the same query budget. Only the P adaptive queries before the final fixed batch count toward the loss.

Seven Lean files check parts of the inequalities and reductions. The two scripts test 300 extended trees, 12 couplings and 120 cases at equal budgets. The oracle simulation and the applications are written proofs.

The proof builds on the tilted search tree of Christ, Korten, Malkin, Mazor and Patel. It uses Finner’s inequality and the functional disjoint-occurrence bound of Goldstein and Rinott.

[Christ, Korten, Malkin, Mazor and Patel, Lemma 6.1](https://arxiv.org/abs/2611.33508v1) · [Finner on generalized Hölder inequalities](https://doi.org/10.1214/aop/1176989534) · [Goldstein and Rinott, Theorem 1.3](https://arxiv.org/abs/1508.07267) · [Small-error quantum search](https://arxiv.org/abs/cs/9904019)

## Replay

Use Python 3.11 or later with assertions enabled in a writable copy. The first script also writes finite_checks.json. The second computes exact individual optima on small product spaces and uses high-precision decimal logarithms for the inequality checks.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v AnalyticCore
lake env leanchecker -v AxiomAudit
lake env leanchecker -v CubeCancellation
lake env leanchecker -v FinalBatch
lake env leanchecker -v PrefixCost
lake env leanchecker -v QuantumFiniteDifference
lake env leanchecker -v ReductionAccounting
python3 -IB check_finite_models.py
python3 -IB query_cost.py
```

## Authorship

Sarvesh Kapre directed the work. OpenAI Codex developed arguments, wrote code, ran checks and drafted the preprint. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
