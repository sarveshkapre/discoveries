# A tower of cubic congruences for a binomial sum

At primes p at least five the binomial sum of A365029 satisfies a congruence at p−1 modulo p³ and a tower of congruences modulo p raised to 3r.

## Scope

Bajaj supplied an earlier reduction. The formal statement, credited to Sudharsan Rajendiran, uses generalized binomial coefficients over the integers. The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  At primes p at least five the binomial sum of A365029 satisfies a congruence at p−1 modulo p³ and a tower of congruences modulo p raised to 3r.

## Sources and earlier formalizations

- Sarvesh Kapre. [A tower of cubic congruences for a binomial sum](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a365029.md). Formalizes.
- [OEIS A365029](https://oeis.org/A365029). Background.
- [Earlier reduction](https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/A365029AllLevelDigitReduction.md). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/statements/oeis-a365029.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a365029.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
