# Positive roots of sums of three trinomial cubes

NathanNT asked whether three cubed real trinomials can attain the bound given by the number of expanded terms. The published general upper bound is 28 positive roots counted with multiplicity. The package records results about particular exponent orderings and the limitations of proposed proofs.

## Three orderings

For a nonzero sum, the upper bound improves to 27 whenever the 30 labeled expanded powers have the same strict order as one of the three rows below. The exponent gaps can vary without a span bound. Label each expanded power by its cube and its degree-three monomial in the three ordered input terms.

| First support | Second support | Third support | Written proof |
| --- | --- | --- | --- |
| (0,1,15) | (2,3,22) | (4,16,17) | [First ordering](orderings/first-order-proof.md) |
| (0,19,20) | (5,6,18) | (7,21,22) | [Second ordering](orderings/second-order-proof.md) |
| (0,21,22) | (3,18,19) | (6,15,16) | [Third ordering](orderings/third-order-proof.md) |

The [released files and replay instructions](orderings/README.md) match Kapre’s December 5 attachment byte for byte. The written proofs derive the coefficient inequalities from Rolle’s theorem. The checkers verify their algebraic and finite subclaims. The [finite span-24 record](../../catalog/records/three-trinomial-cubes-span-24.md) gives NathanNT’s separate reproduction of the earlier search.

## Two limitations of the projection method

The [within-cube example](../../catalog/records/three-trinomial-cubes-within-cube-test.md) uses the same rational magnitudes for all 108 checks. The [single-pair example](../../catalog/records/three-trinomial-cubes-single-pair-test.md) supplies a separate witness for each of 27 pairs. In both examples a different set of inequalities still excludes 28 positive roots. The two scripts are the Python blocks published by Kapre in the linked discussion replies.

From this directory, run the following commands with Python 3.9 or later. Keep assertions enabled.

```sh
python3 -I check_same_cube.py
python3 -I check_single_pair.py
```

The [replay transcript](verification.txt) includes the five Python runs and all three PARI/GP runs. The [source manifest](source.json) identifies the original question, the public proof replies and the digest of the released archive. Mathematical priority beyond these sources and attainability of 28 in the unrestricted problem remain open.

## Extending the fourth ordering

The [sector proof](orderings/remaining-sector.md) covers 3 < T ≤ 131/10, with additional regions beyond it. A [counterexample to the four tests](orderings/four-test-counterexample.md) explains why their conjunction cannot settle this ordering. The witness admits a fifth exclusion. The general question of 28 roots remains open. [Exact checks](orderings/README.md#four-test-extension)
