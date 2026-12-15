# Combining products for the ordinary Apéry companion

Number theory · 2026-12-13 · Alternate proof

**Question.** Can one prove the required kernel descent for A376466 directly?

**Result.** Exponents (1,2,1,0,2) satisfy the balance test. Summing surviving terms gives the digit lemma at every odd prime. The ordinary tower for primes at least five and the failure of the shifted statement are due to Bajaj.

**Verification.** Lean and finite checks. The tower uses additional results from the prior proof. The digit lemma alone does not assert the tower at prime three.

**Method and credit.** Peter Bala posed the A376466 congruences. Rishi Bajaj proved the ordinary one and gave the shifted counterexample. The balance criterion recovers his digit lemma by combining the factors before expanding them. Sarvesh Kapre directed the study. OpenAI Codex developed the combined-product method and the exponent criterion, wrote formal and numerical checks and drafted the manuscript.

**In this archive.** [A balance criterion for binomial digit descent](<../../solves/apery-companion-descent/>)

## Sources

- [Original question](<https://oeis.org/A376466>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/9b1ad3b3a3abd824ba40c6241f3ea2b1b3aeefcc/solves/apery-companion-descent/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/df64222aeef8b3ac95a1e6ee547f3582fc339426/solves/apery-companion-descent>)
- [Bajaj’s proof of the ordinary tower](<https://github.com/rbajaj5/a183068-supercongruence/blob/a1fb5ba98798d258d669a18dcc11bc4e4b425f69/related-results/A376466OrdinaryTower.md>)
- [Bajaj’s shifted counterexample](<https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/A376AperyCompanionReduction.md>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25228229>)
