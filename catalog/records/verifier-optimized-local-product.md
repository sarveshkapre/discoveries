# A support bound for local tests

Query complexity · 2026-12-15 · Optimized bound

**Question.** Can the penalty be reduced when each test uses at most k coordinates and individual success is bounded by η?

**Result.** For t disjoint tests the upper bound is [η exp(k(1−η^(1/k)))]ᵗ. With maximum overlap d, the heterogeneous product has outer exponent 1/d.

**Verification.** Calculus and Lean estimates. The support describes the full score for a fixed candidate. A randomized test may read fewer coordinates per execution. The joint acceptance interpretation uses independent tapes.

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
