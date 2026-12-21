# Four Rolle tests for the ordering of (0,1,12), (2,13,14), (3,15,16)

For this strict ordering the four tests exclude 28 positive roots throughout two regions described below. Each test is indispensable among these four. A subsequent [exact witness](four-test-counterexample.md) shows that all four can fail simultaneously outside these regions.

Translate and scale the input exponents so that the first support is $(0,s,1)$. The other two take the form $(a,1+h,1+k)$ and $(b,1+\ell,1+m)$. The strict ordering of all 30 powers is equivalent to
$$
0<s<a<b<1/3,\qquad 0<h<k<\ell<m<(1-b)/2.
$$
The pure cubes give the order of the nine inputs. The comparisons $3b<1$ and $b+2(1+m)<3$ give the two additional upper bounds. Conversely these inequalities place the powers in the stated order, including $2b+1+m<2$, since $m<(1-b)/2$ and $3b<1$. [Permutation and projection labels](three-test-counterexample.md)

**Uniform sector.** Whenever $1/4\le s<1/3$, the first product alone is strictly greater than one, for all six remaining parameters. A nonzero sum then has at most 27 positive roots counting multiplicity. The proof bounds the contributions of the two other cubes separately. [Analytic proof](four-test-sector.md)

**Four indispensable tests.** A product greater than one excludes 28 roots. The table gives strict dyadic enclosures for the four products at integer exponents. An entry $n$ means $2^n<R<2^{n+1}$. Every row has the same strict order of all 30 labeled powers.

| Three supports | $R_1$ | $R_2$ | $R_3$ | $R_4$ |
| --- | ---: | ---: | ---: | ---: |
| (0,1,600), (2,609,610), (3,622,623) | **198** | −2 | −23 | −9 |
| (0,1,300), (2,301,302), (3,311,312) | −25 | **135** | −27 | −4 |
| (0,1,50000), (7500,50003,50035), (7501,50040,50041) | −1 | −3 | **250558** | −7 |
| (0,1,2400), (12,2422,2423), (765,3195,3196) | −6 | −20 | −15 | **217** |

**Coverage between and around the witnesses.** Normalize each row so its first support ends at 1. Take any convex combination of these four nine-vectors. Now allow each of the 29 consecutive expanded-power gaps to vary by up to 1% of its value at that combination, provided the new gaps also come from three normalized trinomial supports in the same labeled order. At least one of the four products exceeds one everywhere in this region. It contains open sets of exponent shapes and permits unbounded integer exponents after clearing denominators.

### Proof of the regional bound

For label $i$, write $E_i$ for its exponent and $H_i=m_i\prod_{j\ne i}|E_i-E_j|$ for its height, including the multinomial coefficient. For example the first product has normalized log
$$
\log(R_1)/s=\log(H_0H_7/(H_3H_2))+(1/s)\log(H_4H_3/(H_2H_6)).
$$
Each normalized product has the form $\log A+n\log B$ with positive weight $n$. Adding the two projected rows cancels the nine input coefficient magnitudes in each case. The Python checker verifies the four identities on a basis of the exponent variables after clearing the short gap. It enumerates all 512 sign choices. Exactly two globally opposite choices can attain 28 coefficient sign changes, and all seven required projected triples alternate for both. A zero input coefficient leaves at most 24 expanded terms. [Derivation from Rolle's theorem with multiplicity](first-order-proof.md#the-two-rolle-inequalities)

On a simplex inside the convex hull, each positive linear-fractional distance ratio lies between its values at the vertices. Apply this separately to the factors of each height ratio and to $n$. Within an equally spaced cubic block the multinomial factor times the internal distance product is constant, so these factors can be canceled before taking bounds.

For the 1% allowance, write $\lambda=101/99$. Every power difference is a sum of consecutive gaps, so any ratio of two such distances changes by a factor between $1/\lambda$ and $\lambda$. If a distance ratio is $1+u$ or $1/(1+u)$, where $u$ is itself a ratio of power differences, valid lower bounds are $1+u/\lambda$ and $1/(1+\lambda u)$ respectively. This preserves precision when the two distances are close. The checker takes lower bounds for both logarithms and the appropriate endpoint for the positive weight $n$. It computes lower logarithms by integer arithmetic using the positive series for $2\operatorname{atanh}((y-1)/(y+1))$ after dyadic range reduction.

Bisecting the tetrahedron until one lower bound is strictly positive certifies **16,876** tetrahedra, with maximum split depth 27. The four tests certify 3,109, 10,339, 1,748 and 1,680 cells, respectively. This covers every point in the specified region, including the cell boundaries. Outside both proven regions, a [later witness](four-test-counterexample.md) makes all four products strictly less than one. For example, the original representative has $s=1/12$, outside both regions certified here.

### Exact replay

Run in this directory. The Python checker proves the continuous regional bound. PARI/GP independently forms the signed projections at the four integer supports and cross-multiplies the dyadic bounds. It also verifies the symbolic constants in the uniform-sector proof.

~~~sh
python3 -I verify_four_test_region.py
gp -fq -s 512M verify_four_test_vertices.gp
~~~

[Python checker](verify_four_test_region.py) · [PARI/GP checker](verify_four_test_vertices.gp)
