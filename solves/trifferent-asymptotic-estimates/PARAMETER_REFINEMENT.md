# A certified parameter refinement of the Bhandari–Khetan construction

Sarvesh Kapre · 4 December 2026 · certificate update 15 December 2026

[Sun and Ge](https://arxiv.org/abs/2612.20852) now report a stronger exponential lower bound by perfect matchings. This note studies the parameter and distance trade-off in the earlier overlapping construction.

## Result and scope

Using the local rule and random overlapping-constraint construction of
Bhandari and Khetan, *Constructions and Upper Bounds for Trifferent Codes*,
arXiv:2611.33212v1, the certificate in this directory supports

\[
T(n)=\Omega((1162583/1000000)^n)=\Omega(1.162583^n).
\]

More precisely, at lengths \(n=8372k\) the two-stage alteration argument
produces trifferent sets of at least \((1-o(1))1.162583^n\) distinct words.
Their minimum Hamming distance is at least
\((5671/20160)n\), approximately \(0.28129960317n\).

This is a small quantitative refinement of the existing construction, obtained
by changing its degree distribution and deletion threshold and regenerating
part of its finite certificate. The original Bhandari–Khetan parameter gives base 1.162579 and relative distance 9/32. The small gain in base costs some relative distance.

**Formal scope:** `ParameterCuts.lean` was checked with Lean 4.36.0. It proves
the new rational parameter identities and the elementary port-count
inequalities used in the domain exclusions. The entropy coefficient bound,
probabilistic construction, complete finite certificate checker, and
asymptotic conclusion are not formalized in Lean here. No claim of complete
Lean verification of the displayed asymptotic theorem is made.

## Primary source and provenance

- [Paper and ancillary files](https://arxiv.org/abs/2611.33212v1)
- [Full text](https://arxiv.org/html/2611.33212v1)
- [Source package](https://arxiv.org/src/2611.33212v1)

The method, local rule and initial subdivision certificates are due to Siddharth Bhandari and Abhishek Khetan. See the [source and ancillary files](https://arxiv.org/abs/2611.33212v1) and [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/). This adaptation changes the parameters and necessary cuts, repairs witnesses, subdivides further, converts the witnesses to dyadic numbers and gives a separate arithmetic check. It regenerates the local coefficients from the multiplicity profiles. The original programs and tables are available from the authors.

## 1. Parameters and the random set

Retain the alphabet \(\mathbb F_9\), tetracode encoding
\(\psi(a,b)=(a,b,a+b,a-b)\), and the local rule

\[
Q=\{x\in\mathbb F_9^{14}:x\text{ has multiplicities }(4,3,1^7)\}.
\]

Its size is \(N_Q=43589145600\). Define

\[
\alpha=\frac{106}{135},\quad
\delta=\frac{5671}{15120},\quad
e=\frac{1-\alpha}{2}+\frac{\alpha}{3}=\frac{299}{810},\quad
g=\frac{1162583}{1000000}.
\]

Here \(\alpha\) is the fraction of **ports** incident to degree-three
variables. For each positive
integer \(k\), take

| Quantity | Value |
|---|---:|
| Degree-two variables \(m_2\) | \(609k\) |
| Degree-three variables \(m_3\) | \(1484k\) |
| Variables \(m=m_2+m_3\) | \(2093k\) |
| Ports \(D=2m_2+3m_3\) | \(5670k\) |
| Fourteen-port constraints \(r=D/14\) | \(405k\) |
| Encoded ternary length \(n=4m\) | \(8372k\) |

As in the source, choose a uniform wiring with these degrees and independent
uniform affine permutations of \(\mathbb F_9\) at the individual ports.
Accept a word of \(m\) labels when every wired fourteen-tuple after its port permutations belongs to \(Q\). Let \(S\) be the set of accepted label words. Independence of the port
permutations gives

\[
\bar N=\mathbb E|S|=9^m(N_Q/9^{14})^r
       =\left(N_Q^{405}/9^{3577}\right)^k.
\]

The integer checker verifies the integer inequality

\[
N_Q^{405}1000000^{8372}
  >9^{3577}1162583^{8372},
\]

so \(\bar N>g^n\).

## 2. Generalized domain exclusions

This section verifies that changing the parameters does not silently reuse
cuts valid only for the original \(\alpha=11/14,\delta=3/8\).

Put \(u=\delta e\). A collection of \(v\) variables occupies a number
\(p\) of ports satisfying

\[
2v\le p\le3v,\qquad 3v-m_2\le p\le2v+m_3.
\tag{1}
\]

Indeed, writing its degree-two/three counts as \(v_2,v_3\), we have
\(p=2v_2+3v_3\), \(v=v_2+v_3\), \(v_2\le m_2\), and
\(v_3\le m_3\).

For a close pair, \(v<\delta m\), so its unequal port fraction obeys

\[
h_{\mathsf N}\le\min(3u,2u+\alpha/3).
\tag{2}
\]

For a far bad triple let \(h_A\) be its all-equal port fraction and
\(h_1,h_2,h_3\) its three pair-equality fractions. Any pair differs at
at least \(\delta m\) variables. Equation (1) gives, for \(i\ne j\),

\[
h_i+h_j\ge\max\left(2u,\frac{\alpha+6u-1}{2}\right).
\tag{3}
\]

Every variable not in state \(A\) contributes two to the sum of the three
pair distances. There are at least \(3\delta m/2\) such variables.
Using their lower port bound in (1) gives

\[
h_A\le\frac{3-\alpha-9u}{2}.
\tag{4}
\]

Finally let \(v_A,v_i\) count variables in states \(A,B_i\). Adding the
two distance conditions involving \(B_i\) yields
\(v_A-v_i\le m(1-2\delta)\). With \(v_{d,s}\) denoting the count of
degree-\(d\) variables in state \(s\),

\[
\begin{aligned}
D(2h_A-3h_i)
&=6(v_A-v_i)-2v_{2,A}-3v_{3,i}\\
&\le6m(1-2\delta).
\end{aligned}
\]

Therefore

\[
2h_A-3h_i\le3-\alpha-12u.
\tag{5}
\]

Equations (2)–(5) are precisely the parameter-dependent cuts tested by the
verifier. A cell is excluded only when **every vertex strictly violates one
common cut**. Linearity then excludes the entire cell, including its
boundary. These cuts are necessary conditions only. Sufficiency is never
assumed. The elementary integer inequalities behind (1)–(5), including
scaled versions for rational thresholds, are kernel-checked in
`ParameterCuts.lean`.

## 3. Analytic bridge from finite inequalities to code size

Bhandari and Khetan’s general coefficient-counting argument in Sections 2.5–2.6
already allows arbitrary prescribed variable degrees. The changes above
therefore affect its coefficients and cuts while leaving its counting mechanism intact.
Here is the complete specialization needed to use the certificates.

For pairs take states \(E,N\), probabilities \(c=(1,8)/9\), and
polynomial \(A=H_Q\). For bad triples take states \(A,B_1,B_2,B_3\),
probabilities \(c=(1,8,8,8)/81\), and polynomial \(A=F_Q\). These are
exact degree-fourteen polynomials with nonnegative rational coefficients.
The supplied table denominator is \(N_Q\) for pairs and \(N_Q^2\) for
triples, because one first word is fixed by transitivity of the local rule.

Let \(z,x\) be positive vectors. For pairs let the distance tilt \(t\le1\)
and \(\tau=(1,t)\). For triples take three tilts \(t_{12},t_{13},t_{23}\ge1\)
and let \(\tau_s\) be the product of the tilts for the two pairs differing
in state \(s\). In the all-equal state it is 1. Define

\[
R_d(x;t)=\sum_s c_s^{1-d}\tau_s x_s^d
\]

and

\[
\begin{aligned}
B(h;z,x,t)={}&\frac{\log A(z)}{14}
 +\frac{1-\alpha}{2}\log R_2(x;t)
 +\frac{\alpha}{3}\log R_3(x;t)\\
 &-\delta e\sum_j\log t_j
 +\sum_s h_s\log h_s-\sum_s h_s\log(z_sx_s),
\end{aligned}
\tag{6}
\]

where \(0\log0=0\). In a pair term there is one tilt. In a triple term
there are three. The exponent of each tilt is the number of differing
variables for its pair minus \(\delta m\). Thus the tilt product is at
least one on the relevant close pairs or far bad triples, with exactly the
directions specified above.

Use a fixed linear identification of \(\mathbb F_9\) with \(\mathbb F_3^2\) for the tetracode. One port sees a uniform label. For a fixed unequal pair it sees a uniform ordered pair of different labels by sharp two-transitivity. A bad triple of labels has only one or two distinct entries at each position. After fixing its equality pattern the same argument applies. A triple of label words is trifferent exactly when its tetracode images are. At any coordinate with a repeated label at most two encoded symbols occur per subcoordinate. Indeed for three distinct points of the ternary affine plane their three pair differences meet at most three of the four kernel directions. The functional for any missing direction separates all three points.

To see the coefficient bound, write \(L_s=Dh_s\). Uniform wiring makes the
normalized expected count at type \(L\) a product of two nonnegative
coefficients divided by \(\binom D{(L_s)}\). Bound the constraint
coefficient by \(A(z)^r/z^L\), and the restricted variable coefficient by
\(\prod_jt_j^{-\delta m}R_2(x;t)^{m_2}R_3(x;t)^{m_3}/x^L\).
In detail, at an independent uniform coordinate the state has probability \(c_s\). A variable of degree \(d\) copies that state to \(d\) ports. Its likelihood ratio to independent port states on this assignment is \(c_s^{1-d}\). Independent port permutations make the actual labels uniform conditional on their states. Conditional on acceptance of independent label words at one constraint, the unnormalized state-count polynomial restricted to bad coordinates is \(A\). The probability of acceptance was removed by normalizing by the corresponding power of \(\bar N\). A fixed port state assignment has uniform permutation among all assignments of its type, giving the multinomial divisor. The elementary type bound
\(\binom D{(L_s)}\ge(D+1)^{-(q-1)}\exp(DH(h))\), for \(q\) states,
then bounds the type contribution by
\((D+1)^{q-1}\exp(DB(h;z,x,t))\). There are at most
\((D+1)^{q-1}\) types. This accounts for the polynomial factors 2 for
pairs and 6 for triples below.

For each fixed witness \(z,x,t\), expression (6) is a convex function of
\(h\). Consequently its value on a simplex is at most the maximum of its
values at the vertices. The binary subdivisions cover the full pair
interval and the ordered triple simplex. Symmetry in the three pair states
extends the latter to the entire simplex.

All retained vertices in the new certificate satisfy

\[
B_2+4e\log g<-10^{-9},\qquad
B_3+8e\log g<-10^{-9}.
\tag{7}
\]

The proof here uses strict comparison of upward-rounded products after division by \(1-10^{-9}\). The inequality \(\log(1-u)<-u\) for \(0<u<1\) gives (7). See [the checker argument](INDEPENDENT_VERIFIER.md). The results apply to the published dyadic rows, including the boundaries.

| Certificate | Leaves | Excluded | Checked vertices |
|---|---:|---:|---:|
| Pair | 16 | 1 | 30 |
| Triple | 12,792 | 300 | 49,968 |

In the ordered close-pair count one may include pairs of a word with itself. Such terms only enlarge the bound, and deletions below are performed only on distinct words. Let \(b_2=\mathbb E N_2/\bar N^2\) count normalized ordered close pairs
and \(b_3=\mathbb E N_3/\bar N^3\) normalized far bad ordered triples,
as in the source. The preceding bounds give

\[
b_2\le(D+1)^2e^{-D/10^9}g^{-n},\qquad
b_3\le(D+1)^6e^{-D/10^9}g^{-2n}.
\tag{8}
\]

These inequalities hold for every positive integer \(k\). They imply
\(g^nb_2\to0\) and \(g^{2n}b_3\to0\).

Set \(M=g^n\), thin the accepted random set by the fixed probability
\(M/\bar N\), delete one word from each close pair, and then delete one
word from each remaining bad triple. The first-moment alteration argument
gives a surviving set of size at least

\[
M-M^2b_2-M^3b_3=(1-o(1))g^n.
\]

All surviving label words have pairwise distance at least \(\delta m\)
and no bad triple. The injective tetracode map converts them to a trifferent
ternary set of length \(4m\), multiplying distances by three. This proves
the displayed subsequence assertion and its distance guarantee. Padding
with zero coordinates from the largest multiple of 8372 below an arbitrary
length gives \(T(n)=\Omega(g^n)\).

No concentration statement for the number of accepted words was used. In
particular, the proof does not substitute a ratio of expectations for the
expectation of a random ratio. No polynomial relaxation is interpreted as a
realizable code. Realization comes from the random-set/thinning/deletion
argument itself.

## 4. Certificate adaptation

The triple refinement kept the original 300 excluded cells. The local working notes record modifications to 959 old cells, with 1,079 additional bisections and six further bisections on the pair side. Only the final cells, parameters, and rational witnesses enter the proof. The two compact data files and their SHA-256 checksums are described in the [verification guide](INDEPENDENT_VERIFIER.md). The two profiles, their counts and the four-state recurrence follow Bhandari and Khetan, Appendix A.

Numerical optimization suggested a value near 1.1625831504 in this family. The proof certifies 1.162583. Optimality within this family remains open here.
