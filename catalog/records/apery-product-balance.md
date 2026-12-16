# An exponent test for termwise binomial digit descent

Number theory · 2026-12-13 · Written theorem

**Question.** For which exponents does the five-factor product descend on dividing its indices by an odd prime p?

**Result.** With r = vₚ(N) ≥ 1, the criterion is m ≥ 2 and b + d ≡ a + c modulo pʳ. The entries (1,0) and (1,1) force it.

**Verification.** Algebra checked in Lean. The criterion concerns the individual entries. Cancellation could still occur after summation.

**Method and credit.** Peter Bala posed the A376466 congruences. Rishi Bajaj proved the ordinary one and gave the shifted counterexample. The balance criterion recovers his digit lemma by combining the factors before expanding them. Sarvesh Kapre directed the study. OpenAI Codex developed the combined-product method and the exponent criterion, wrote formal and numerical checks and drafted the manuscript.

**In this archive.** [A balance criterion for binomial digit descent](<../../solves/apery-companion-descent/>)

## Sources

- [Original question](<https://oeis.org/A376466>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/9b1ad3b3a3abd824ba40c6241f3ea2b1b3aeefcc/solves/apery-companion-descent/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/df64222aeef8b3ac95a1e6ee547f3582fc339426/solves/apery-companion-descent>)
- [Bajaj’s proof of the ordinary tower](<https://github.com/rbajaj5/a183068-supercongruence/blob/a1fb5ba98798d258d669a18dcc11bc4e4b425f69/related-results/A376466OrdinaryTower.md>)
- [Bajaj’s shifted counterexample](<https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/A376AperyCompanionReduction.md>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25228229>)
