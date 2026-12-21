# All four Rolle products can fail at the same gaps

Consider the three integer supports

$$
(0,1,150000),\qquad (30,150066,150224),\qquad (240,150940,150980).
$$

They have $T=150000$. All four designated products are strictly below one, so these tests cannot exclude 28 positive roots throughout the ordering. A fifth pair does exclude 28 at these particular supports, for every coefficient assignment giving a nonzero sum.

## Order and location

Label each cube's ten terms $aaa,aab,aac,abb,abc,acc,bbb,bbc,bcc,ccc$, starting at 0, 10 and 20. Sorting the powers here and at $(0,1,12),(2,13,14),(3,15,16)$ gives the same permutation:

~~~text
0 1 3 6 10 20 2 4 7 11 12 21 22 5 8 13 14 15 23 24 25 9 16 17 18 19 26 27 28 29
~~~

The new consecutive gaps are

~~~text
1 1 1 87 630 149280 1 1 124 158 1136 40 148540 1 161
158 158 1642 40 40 147800 198 158 158 158 2148 40 40 40
~~~

Dividing by 150000 gives $(s,a,b,h,k,\ell,m)=(1,30,240,66,224,940,980)/150000$ in the previous normalization. This satisfies $8h+9s<7/10$, $a<5/32$, and $24m>a-s$. Its first normalized gap is smaller than $0.99/50000$, the smallest permitted by the earlier interpolation certificate. [Previously certified regions](remaining-sector.md) · [Interpolation region](four-test-region.md)

## Exact products

For label $i$ let $H_i=m_i\prod_{j\ne i}|E_i-E_j|$, including its multinomial factor. For a triple $(i,j,k)$ in increasing exponent order put $p=E_j-E_i$, $q=E_k-E_j$, and use the raw integer-gap ratio $(H_i/H_j)^q(H_k/H_j)^p$. In each row the product of the two ratios cancels every input coefficient magnitude. The Python replay verifies this cancellation for all nine inputs.

| Product | Retained triples | Strict bounds |
| --- | --- | --- |
| $R_1$ | (0,2,4) and (3,6,7) | $2^{-3}<R_1<2^{-2}$ |
| $R_2$ | (0,2,4) and (5,8,9) | $2^{-4}<R_2<2^{-3}$ |
| $R_3$ | (13,16,17) and (14,15,19) | $2^{-38770}<R_3<2^{-38769}$ |
| $R_4$ | (23,26,27) and (24,25,29) | $2^{-3749}<R_4<2^{-3748}$ |
| Further pair | (20,21,22) and (24,25,26) | $2^{10546}<R_5<2^{10547}$ |

One common rational choice even satisfies all seven individual inequalities underlying $R_1,\ldots,R_4$. In increasing exponent order, the signed coefficient triples are
$$
(1,-469/463,1),\qquad (1,-11/7,1),\qquad (-1,-11/10,1).
$$
For these signs the expansion has 28 coefficient sign changes. Among all 512 nonzero-input sign assignments only this one and its global reversal reach 28. The fifth pair projects to alternating signs in both cases. If 28 positive roots existed, counted with multiplicity, Rolle's theorem would require its product to be at most one. Its strict lower bound therefore gives at most 27 at these supports. A zero input coefficient leaves at most 24 expanded terms. Whether 27 bounds the root count throughout the ordering remains unresolved. [Projection and cancellation argument](first-order-proof.md#the-two-rolle-inequalities)

## Exact replay

Run in this directory. Python uses the integer logarithm bounds from its sibling file to certify both sides of each dyadic enclosure. The standalone PARI/GP checker expands the signed rational trinomials, applies the 27 eliminations for each retained triple, and compares the resulting products by integer cross-multiplication.

~~~sh
python3 -I verify_four_test_counterexample.py
gp -fq -s 768M verify_four_test_counterexample.gp
~~~

[Python checker](verify_four_test_counterexample.py) · [Python integer-log dependency](verify_four_test_region.py) · [Standalone PARI/GP checker](verify_four_test_counterexample.gp)
