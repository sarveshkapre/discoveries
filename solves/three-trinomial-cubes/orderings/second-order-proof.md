# The Rolle product for the ordering of (0,19,20), (5,6,18), (7,21,22)

**Theorem.** Throughout the strict order of the 30 labeled cubic powers represented by $(0,19,20),(5,6,18),(7,21,22)$, the combined Rolle product $A^sB^t$ is strictly greater than one. Consequently a nonzero sum of cubes of three real trinomials with this order has at most **27 positive roots counted with multiplicity**. With either of the two input sign patterns allowing 28 coefficient sign changes, the upper bound is **26**. There is no bound on the degree or on the sizes of the gaps within this order.

## The product forced by 28 roots

Within each cube, label the monomials $aaa,aab,aac,abb,abc,acc,bbb,bbc,bcc,ccc$ in that order, with input exponents increasing from $a$ to $c$. Start the three sets of labels at 0, 10 and 20. For each label $i$ let $E_i$ be its expanded power and $m_i$ its multinomial coefficient. Put $H_i=m_i\prod_{j\ne i}|E_i-E_j|$. Write the three input exponents of the middle cube as $h,h+s,h+t$. The two ratios use its heights but include distances to all 30 powers:
$$
 A=\frac{H_{10}H_{17}}{H_{12}H_{13}},\qquad
 B=\frac{H_{14}H_{13}}{H_{12}H_{16}}.
$$

An enumeration of the 512 choices of nine nonzero coefficient signs leaves just two with at least 28 sign changes, masks 202 and 309, which are global opposites. Each has exactly 28 changes. For each, the projections to labels $(10,12,14)$ and $(13,16,17)$ both have alternating signs. The sign enumeration depends only on the ordering. A missing input term leaves at most 24 powers in total.

For clarity, project to three powers by eliminating each of the other 27 powers $d$ with $P\mapsto xP'-dP=x^{d+1}(P/x^d)'$. If $P$ has at least 28 positive roots counted with multiplicity, each projected trinomial must have a positive root by Rolle's theorem. For a projection with gaps $p,q$ and absolute coefficients $U,V,W$, this implies $V\ge\min_{x>0}(Ux^{-p}+Wx^q)$. Substituting the minimum and factoring out the retained gaps gives a weighted sum of the three log heights plus their log input magnitudes that must be nonpositive. The weights are $(q,-p-q,p)$. [Full projection calculation](first-order-proof.md#the-two-rolle-inequalities)

The weights of the two selected triples are $(s,-s-t,t)$ and $(t-s,-t,s)$. When the inequalities are added, the powers of each input coefficient magnitude cancel. Thus 28 positive roots would require $A^sB^t\le1$.

## A bound from the order alone

Subtract $h$ from every input exponent and divide the result by $s$. All differences used in the height ratios scale equally. The three input triples now have the form $(-w,q,r),(0,1,T),(a,b,c)$, with $T=t/s$. In the representative these are $(-5,14,15),(0,1,13),(2,16,17)$. The following strict comparisons come from labeled powers and therefore hold everywhere in the prescribed order:
$$
 w>0,\qquad T<q<r,\qquad T<b<c,\qquad 3<q-2w<r-2w<3a<T .
$$
For example, the last chain compares labels $16,1,2,20,12$. In particular $a>1$, $T>3a$, and $w>(T-3a)/2$.

For the selected middle cube alone, put the powers in local label order $P=(0,1,T,2,T+1,2T,3,T+2,2T+1,3T)$. Let $J_1,J_2$ be $A,B$ formed using only the internal heights $I_i=m_i\prod_{j\ne i}|P_i-P_j|$ of those ten powers. Direct multiplication gives
$$
 J_1=1+\frac{10T(7T^2-T+10)}{(T-3)(T-2)(2T-1)(3T-2)},\qquad
 J_2=1+\frac{5(14T^2-41T+32)}{6(T-3)^2(2T-3)} .
$$

Each external power $z$ contributes one distance ratio to each height ratio. On the three intervals used below, $z<0$, $3<z<T$, and $z>T+2$, these ratios are positive and given by
$$
 f_1(z)=\frac{z(z-T-2)}{(z-T)(z-2)}
       =1-\frac{2T}{(z-T)(z-2)},\qquad
 f_2(z)=\frac{(z-T-1)(z-2)}{(z-T)(z-3)}
       =1-\frac{T-2}{(z-T)(z-3)} .
$$
Both functions decrease for $z<0$ and increase for $z>T+2$. This follows by differentiating $1-n_k/((z-T)(z-d_k))$, where $(n_1,d_1)=(2T,2)$ and $(n_2,d_2)=(T-2,3)$. For $3<z\le3a<T$, the factors $T-z$ and $z-d_k$ are at most $T-3$ and $3a-d_k$. Thus
$$
 f_k(z)\ge\ell_k=1+\frac{n_k}{(T-3)(3a-d_k)} .
$$

Set $v=T-3a>0$. The table bounds all 20 external factors.

| External powers | Count | Lower bound for each factor |
|---|---:|---|
| $-3w$ | 1 | $f_k(-3v/2)$ |
| $q-2w,\ r-2w$ | 2 | $\ell_k$ |
| One $-w$ and two from $q,r$ | 3 | $f_k(3(T+1)/2)$ |
| From $q,r$ alone | 4 | $f_k(3T)$ |
| $3a$ | 1 | $f_k(3a)$ exactly |
| Two $a$ and one from $b,c$ | 2 | $f_k(T+2a)$ |
| One $a$ and two from $b,c$ | 3 | $f_k(2T+a)$ |
| From $b,c$ alone | 4 | $f_k(3T)$ |

For the first row, $-3w<-3v/2<0$, so the decreasing branch gives a lower bound. For the third row the least power is $2q-w=(3q+(q-2w))/2>3(T+1)/2$. Each evaluation point in a right-hand interval exceeds $T+2$ because $T>3$ and $a>1$.

Combining the internal ratio with all the external bounds yields $A\ge K_1$ and $B\ge K_2$, with
$$
 K_k=J_k\, f_k(-3v/2)\,\ell_k^2\, f_k(3(T+1)/2)^3\, f_k(3T)^8\,
          f_k(3a)\, f_k(T+2a)^2\, f_k(2T+a)^3 .
$$
All factors are strictly positive.

## Exact certificate

Substitute $a=1+u$ and $T=3+3u+v$. The prescribed order forces $u,v>0$; the bounds below hold for the whole positive quadrant. Clear denominators in the two rational differences. The counts below are the numbers of positive polynomial coefficients. Every other coefficient is zero.

| Difference | Unreduced numerator, Python | Reduced numerator, PARI/GP | Reduced denominator, PARI/GP |
|---|---:|---:|---:|
| $K_2-1$ | 1,419 | 934 | 806 |
| $K_1K_2-1$ | 5,324 | 930 | 860 |

Consequently $B\ge K_2>1$ and $AB\ge K_1K_2>1$. Since $t>s>0$, the claimed strict sign follows:
$$
 A^sB^t=(AB)^s B^{t-s}>1.
$$
This contradicts the necessary condition for 28 positive roots. For the two sign assignments with 28 changes, Descartes' parity rule also rules out 27 roots counted with multiplicity. Other strict orders and collisions are outside this theorem.

## Replay

Run from this directory. The standard-library Python checker builds the internal height factors directly from the cubic monomials, checks the signs of the affine distance factors throughout the positive quadrant, and expands the integer polynomials. It also verifies the ordering comparisons, the sign masks, the projected signs, and the cancellation of the input magnitudes. The PARI/GP checker uses the displayed closed forms and reduces the rational functions before counting coefficients.

~~~sh
python3 -I verify_second_order.py
gp -fq -s 256M verify_second_order.gp
~~~

[Python checker](verify_second_order.py) · [PARI/GP checker](verify_second_order.gp) · [Comparison of all 131 recorded pairs and orderings](README.md)
