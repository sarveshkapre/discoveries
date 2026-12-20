# Two Rolle tests can fail together in the ordering of (0,1,12), (2,13,14), (3,15,16)

Take the integer supports **$(0,1,2000),(124,2001,2002),(125,2936,2937)$**. Their 30 labeled expanded powers have the same strict ordering as the representative. At these gaps both recorded pair tests have product strictly below one. A different pair excludes 28 positive roots at these particular supports.

## Exact counterexample

Use labels 0–9, 10–19 and 20–29 for the three cubes, in local order $aaa,aab,aac,abb,abc,acc,bbb,bbc,bcc,ccc$. Sorting the labeled powers in either example gives the following permutation. In each case all 30 powers are distinct.

~~~text
0 1 3 6 10 20 2 4 7 11 12 21 22 5 8 13 14 15 23 24 25 9 16 17 18 19 26 27 28 29
~~~

Write $E_i$ for the exponent at label $i$ and $H_i=m_i\prod_{j\ne i}|E_i-E_j|$, including the multinomial factor $m_i$. A triple $L=(i,j,k)$ in increasing exponent order has gap weights $(q,-p-q,p)$, where $p=E_j-E_i$ and $q=E_k-E_j$. Put $R(L)=(H_i/H_j)^q(H_k/H_j)^p$. This convention uses the actual integer gaps and compares a paired product with one. For an alternating projected triple, 28 positive roots require its ratio, including the coefficient magnitudes, to be at most one. This follows by eliminating the other 27 powers with Rolle's theorem and minimizing the resulting three-term expression on the positive axis. [Projection calculation](first-order-proof.md#the-two-rolle-inequalities)

The two recorded tests have a shared triple $S=(0,2,4)$, paired respectively with $U=(3,6,7)$ and $V=(5,8,9)$. At the new supports their exponent triples are $(0,2000,2001)$, $(2,3,2002)$ and $(4000,4001,6000)$. The input magnitude powers of $S$ are $(-1999,2000,-1)$ on the first trinomial; those of $U$ and $V$ are $(1999,-2000,1)$. Thus each pair cancels the input magnitudes exactly. Integer cross-multiplication gives the strict enclosures

$$
 0.88609522<R(S)R(U)<0.88609523,\qquad
 0.80044272<R(S)R(V)<0.80044273.
$$

One coefficient assignment even satisfies all three individual projection inequalities simultaneously. Take the following trinomials:
$$
 1-x+2^{-28}x^{2000},\qquad
 x^{124}-x^{2001}+x^{2002},\qquad
 -x^{125}-x^{2936}+x^{2937}.
$$
Their sum of cubes has 28 coefficient sign changes. With these magnitudes the three individual ratios are $2^{28}R(S)$, $2^{-28}R(U)$ and $2^{-28}R(V)$. Multiplying each by $10^8$ and taking its floor gives $92{,}161{,}943$, $96{,}145{,}457$ and $86{,}851{,}762$, respectively. Each ratio is strictly below one.

## What happens to the root bound

At the same supports use instead the triples $(13,16,17)$ and $(14,15,19)$ from the second cube. They retain powers $(4126,6003,6004)$ and $(4127,4128,6006)$. Their weights are $(1,-1878,1877)$ and $(1878,-1879,1)$. Their input magnitude powers cancel, and their height product exceeds $2^{2262}$. Both project to alternating signs for each of the only two input sign assignments with at least 28 coefficient sign changes (masks 210 and 301, global opposites). Thus these particular supports have at most 27 positive roots counting multiplicity over all coefficients. A zero input coefficient leaves at most 24 expanded terms. This argument evaluates the replacement pair at the given gaps; coverage of the whole ordering by a larger set of tests remains a separate question.

## Exact replay

From this directory run the standard-library Python checker. It verifies the ordering, all 512 sign masks, cancellation of all input magnitude powers, and both strict rational bounds. It also expands the nine explicit coefficients by ordered multiplication and checks all five projected trinomials directly.

~~~sh
python3 -I verify_two_test_counterexample.py
~~~

[Exact checker](verify_two_test_counterexample.py) · [Order comparison](README.md)
