# Integer and rational lines under reduction modulo a prime

One signed integer line can fit at most one of (0,1) and (2,2), while one modular line fits both for every odd modulus at least three. On the grid through n, affine fitting over the rationals and over a prime field agree for p > n², including weighted agreement thresholds.

## Scope

The two-point counterexample addresses the positive-gap convention of AICR 0074. The printed Definition 5.36 uses the opposite subtraction order. The sharp normalized gap 1 − 1/(n+1) concerns nonnegative integer coefficients and a nonempty input set.

## Compared declarations

- [`LineFitting.two_point_gap`](LineFitting.lean)  
  The two-point example separates signed integer fitting from fitting modulo any odd modulus at least three.
- [`LineFitting.affine_fit_iff`](GridIncidence.lean)  
  Above the squared grid bound, prime fields and the rationals agree on existence of an affine fit.
- [`LineFitting.weighted_agreement_iff`](GridIncidence.lean)  
  The same comparison holds for every threshold on nonnegative weighted agreement.
- [`LineFitting.normalized_gap_le`](NonnegativeGap.lean)  
  A constant line gives the stated universal normalized loss bound on every nonempty subgrid.
- [`LineFitting.decreasing_attains`](NonnegativeGap.lean)  
  The decreasing example attains that gap for nonnegative integer coefficients.

## Sources and earlier formalizations

- Sarvesh Kapre. [Integer and rational lines under reduction modulo a prime](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/line-fitting-mod-prime/paper.pdf). Formalizes.
- [AICR 0074, positive-gap formulation](https://aicr.info/c/0074/). Background.
- Doerner, Haitner, Ishai, Makriyannis. [Definition 5.36 and Conjecture 5.37](https://eprint.iacr.org/2025/1722). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/line-fitting-mod-prime). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
