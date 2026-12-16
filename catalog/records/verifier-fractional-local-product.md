# A product bound at equal query budgets

Query complexity · 2026-12-15 · Product inequality

**Question.** After Q classical queries to a finite product oracle, how large can the expected weighted product of selected local scores be?

**Result.** With positive fixed weights and loads at most one, the bound is exp(C) times the weighted product of the Q-query single-score bounds. One can take C as the sum bound for c + (1−c) log(1−c) over queried loads, or charge P/e before a compatible final batch.

**Verification.** Written proof and Lean estimates. In the disjoint case every fixed final batch is compatible. The fractional case uses the mixture condition of Theorem 1 or an empty batch. This removes the extra support reads in the earlier argument.

**Method and credit.** The proof builds on the tilted search tree of Christ, Korten, Malkin, Mazor and Patel. It uses Finner’s inequality and the functional disjoint-occurrence bound of Goldstein and Rinott. Sarvesh Kapre directed the work. OpenAI Codex developed arguments, wrote code, ran checks and drafted the preprint.

**In this archive.** [Adaptive search for local witnesses at equal query budgets](<../../solves/verifier-local-products/>)

## Sources

- [Christ, Korten, Malkin, Mazor and Patel, Lemma 6.1](<https://arxiv.org/abs/2611.33508v1>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/db8b843c1b6868b3ad178a65184fd56422feec9a/solves/verifier-local-products/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/31149437731714de308924ff0d0a117ea309107b/solves/verifier-local-products>)
- [Finner on generalized Hölder inequalities](<https://doi.org/10.1214/aop/1176989534>)
- [Goldstein and Rinott, Theorem 1.3](<https://arxiv.org/abs/1508.07267>)
- [Small-error quantum search](<https://arxiv.org/abs/cs/9904019>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269420>)
