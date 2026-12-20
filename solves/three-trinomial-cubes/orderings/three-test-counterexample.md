# Three Rolle tests can fail at the same gaps

Take the supports

$$
(0,1,4500),\qquad (650,4501,4502),\qquad (700,4503,4504).
$$

All 30 powers are distinct. Label each cube's terms in the order $aaa,aab,aac,abb,abc,acc,bbb,bbc,bcc,ccc$, starting at 0, 10 and 20 for the three cubes. Sorting the labels by exponent gives the same permutation here and at $(0,1,12),(2,13,14),(3,15,16)$.

~~~text
0 1 3 6 10 20 2 4 7 11 12 21 22 5 8 13 14 15 23 24 25 9 16 17 18 19 26 27 28 29
~~~

For label $i$, let $H_i=m_i\prod_{\ell\ne i}|E_i-E_\ell|$, where $E_i$ is its exponent and $m_i$ its multinomial factor. For a triple $(i,j,k)$ with increasing powers, put $p=E_j-E_i$, $q=E_k-E_j$ and $R=(H_i/H_j)^q(H_k/H_j)^p$. Each row below pairs two triples whose input coefficient magnitudes cancel in the product. For 28 positive roots, Rolle's theorem requires each such product to be at most one when both projected triples have alternating signs. The checkers use the full integer gaps. [Derivation](first-order-proof.md#the-two-rolle-inequalities)

| Cube | First triple | Second triple | Exact enclosure for the product |
| --- | --- | --- | --- |
| First | (0,2,4) | (3,6,7) | $(0.92388593,0.92388594)$ |
| First | (0,2,4) | (5,8,9) | $(0.40296208,0.40296209)$ |
| Second | (13,16,17) | (14,15,19) | $(2^{-1356},2^{-1355})$ |
| Third | (23,26,27) | (24,25,29) | Greater than $2^{4931}$ |

One rational assignment strictly satisfies all five individual inequalities underlying the first three products. The trinomials are

$$
1-x+\frac{x^{4500}}{100000},\qquad
x^{650}-x^{4501}+\frac54 x^{4502},\qquad
-x^{700}-x^{4503}+x^{4504}.
$$

Their sum of cubes has 28 coefficient sign changes. Of the 512 input sign assignments, only these signs and their global reversal reach 28 changes. Both give alternating signs after the projections in the fourth row. Its product exceeds one for every choice of nonzero magnitudes, excluding 28 positive roots at these supports. A zero input coefficient leaves at most 24 terms. Thus the bound here is 27 counting multiplicity for a nonzero sum. Coverage of the entire ordering by four tests remains unresolved.

## Exact replay

Run from this directory. Python checks the labeled ordering, sign enumeration, coefficient cancellation, and product bounds by integer arithmetic. PARI/GP independently expands the signed cubes and applies the 27 eliminations directly for each retained triple, using rational arithmetic.

~~~sh
python3 -I verify_three_test_counterexample.py
gp -fq -s 256M verify_three_test_counterexample.gp
~~~

[Python checker](verify_three_test_counterexample.py) · [PARI/GP checker](verify_three_test_counterexample.gp)
