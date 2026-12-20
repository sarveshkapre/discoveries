# Question 3 · Three strict exponent orderings

Each proof covers every choice of input exponents preserving the strict order of the 30 labeled expanded powers in its representative. The bound is 27 positive roots counted with multiplicity for a nonzero sum of three cubed real trinomials.

| Representative input supports | Proof |
|---|---|
| (0,1,15), (2,3,22), (4,16,17) | [First proof](first-order-proof.md) |
| (0,19,20), (5,6,18), (7,21,22) | [Second proof](second-order-proof.md) |
| (0,21,22), (3,18,19), (6,15,16) | [Third proof](third-order-proof.md) |

From the directory containing the extracted files, run the three exact checkers with Python 3.9 or later. They require only the standard library.

~~~sh
python3 -I verify_first_order.py
python3 -I verify_second_order.py
python3 -I verify_third_order.py
~~~

For a second calculation of the polynomial coefficients, use PARI/GP.

~~~sh
gp -fq -s 256M verify_first_order.gp
gp -fq -s 256M verify_second_order.gp
gp -fq -s 256M verify_third_order.gp
~~~

The Python checks find zero negative coefficients in every required positivity comparison. The first two checks report 799 and 3,014, then 1,419 and 5,324 positive coefficients. The third reports 455 in each internal comparison and 8,545 in each external comparison.

The unrestricted 28-root question remains open.

## Four-test extension

Read the [two-test](two-test-counterexample.md) and [three-test](three-test-counterexample.md) obstructions, the [four inequalities](four-test-region.md), the [first sector](four-test-sector.md), the [extended sector](remaining-sector.md) and the [four-test obstruction](four-test-counterexample.md) in sequence. These supplements extend the original three-ordering archive.

From this directory, run the following with Python 3 and PARI/GP. The checks use exact rational, integer and polynomial arithmetic. They supplement the written proofs.

~~~sh
set -e
for file in verify_two_test_counterexample.py verify_three_test_counterexample.py verify_four_test_counterexample.py verify_four_test_region.py verify_remaining_sector.py; do
  python3 -IB "$file"
done
for file in verify_three_test_counterexample.gp verify_four_test_counterexample.gp verify_four_test_vertices.gp verify_remaining_sector.gp; do
  gp -fq -s 768M "$file"
done
~~~
