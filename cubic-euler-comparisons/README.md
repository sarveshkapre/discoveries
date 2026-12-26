# Divisor profiles and a degree-ten obstruction

Three exact integer identities describe the divisor difference operator. A three-point evaluation shows that a family of symmetric polynomials of degree ten can produce no nonzero multiple of the target monomial.

## Scope

The obstruction is confined to the displayed polynomial family. The divisor specialization, reduced-logarithm argument and Euler-product congruences are outside the Lean statements.

## Compared declarations

- [`ReducedEuler.square_profile`](DivisorProfiles.lean)  
  The divisor difference on xy gives minus twice the product.
- [`ReducedEuler.fourth_profile`](DivisorProfiles.lean)  
  The degree-six profile gives 36 times the cube of the product.
- [`ReducedEuler.odd_profile`](DivisorProfiles.lean)  
  The parity-weighted difference vanishes unless both indices are odd.
- [`ReducedEuler.annihilator`](DivisorProfiles.lean)  
  A three-point functional annihilates every image of the specified degree-ten family.
- [`ReducedEuler.sixth_obstruction`](DivisorProfiles.lean)  
  Only the zero multiple of the target monomial is attainable in this family.

## Sources and earlier formalizations

- Sarvesh Kapre. [A divisor convolution for squares of reduced Euler logarithms](https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/cubic-euler-comparisons/paper.pdf). Formalizes.
- [OEIS A023871](https://oeis.org/A023871). Background.
- Huard, Ou, Spearman, Williams. [Divisor convolution, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/249.pdf). Background.
- Rishi Bajaj. [Reduction to reduced logarithms](https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/EulerProductCubicCartierMoments.md). Background.
- Lien-Hung Su. [Euler-product congruences](https://doi.org/10.5281/zenodo.23696124). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/09637739d44317d8a3f5797ea71a13477390cbf6/solves/cubic-euler-comparisons). Public proof sources adapted to the module system for Lean 4.36.0. The original statements are listed separately.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/13674). Hennyrick supplied a prior Lean proof for A023871.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
