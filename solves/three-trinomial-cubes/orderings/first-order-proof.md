# A positive-root bound for the ordering of (0,1,15), (2,3,22), (4,16,17)

**Theorem.** Let the 30 labeled cubic monomials of three real trinomials have the same strict order of exponents as those of $(0,1,15),(2,3,22),(4,16,17)$. Their nonzero sum of cubes has at most **27 positive roots counted with multiplicity**, for arbitrary gaps between the input exponents. For the two coefficient sign assignments with 28 changes the bound is **26**.

The combined Rolle product is strictly greater than one everywhere in this ordering. Its first height ratio can drop below one. The proof bounds the second ratio and the product of both ratios.

## The two Rolle inequalities

Label the ten monomials of each trinomial cube $aaa,aab,aac,abb,abc,acc,bbb,bbc,bcc,ccc$ in that order, where the three inputs are sorted by exponent. Use labels 0–9 for the first cube, 10–19 for the second and 20–29 for the third. Write $E_i$ for an expanded exponent, $m_i$ for its multinomial coefficient, $\alpha_i$ for its vector of input multiplicities and $H_i=m_i\prod_{j\ne i}|E_i-E_j|$. If $y$ is the vector of nine log input magnitudes, the log of the absolute expanded coefficient at $i$ is $\log m_i+\alpha_i\cdot y$.

Suppose the sum has at least 28 positive roots. With all nine coefficients nonzero, Descartes’ rule requires at least 28 coefficient sign changes. Enumerating the 512 input sign assignments leaves exactly the two globally opposite masks 233 and 278. Each gives 28 changes. Bit $i$ records a negative sign on input $i$, indexed from zero. For both masks the triples of labels $(0,2,4)$ and $(3,6,7)$ have alternating signs after the following elimination. These sign checks use only the order. A zero input coefficient leaves at most $4+10+10=24$ expanded powers and hence at most 23 positive roots.

For each of the 27 powers $d$ outside a retained triple apply $P\mapsto xP'-dP=x^{d+1}(P/x^d)'$. Rolle's theorem, including multiplicity, leaves at least one positive root in the final trinomial. For retained powers $h<i<j$ put $p=i-h,\ q=j-i$. At a positive root of the projected trinomial with absolute coefficients $U,V,W$, the middle coefficient satisfies $V=Ux^{-p}+Wx^q$. Minimizing this expression gives
$V^{p+q}p^pq^q\ge U^qW^p(p+q)^{p+q}$. The three factors omitted from the full heights at the retained labels are respectively $p(p+q)$, $pq$, and $q(p+q)$. Substitution cancels the gap factors, so the weighted sum of $\log H_i+\alpha_i\cdot y$ with weights $(q,-p-q,p)$ is nonpositive.

Let the offsets of the first trinomial from its smallest exponent be $0,s,t$. The two rows have respective weights $(s,-s-t,t)$ and $(t-s,-t,s)$. Their weighted input multiplicity vectors sum to zero. Adding leaves the necessary condition

$$
 A^sB^t\le1,\qquad
 A=\frac{H_0H_7}{H_2H_3},\qquad B=\frac{H_4H_3}{H_2H_6}.
$$

## Bounds that use only the ordering

Subtract the smallest input exponent and divide all input offsets by $s$. Expanded differences scale by the same constant, so $A$ and $B$ are unchanged. Denote the normalized inputs by $(0,1,T),(p,q,r),(a,b,c)$, where $T=t/s$. The strict order implies
$$
 1<p<q<a,\qquad 3a<T,\qquad p+2r>3T,\qquad T<b<c.
$$
The comparisons of input exponents follow by comparing their pure cubes. The two mixed comparisons are between labels 20 and 2, and between 15 and 9. In particular $T>3a>3$.

The ten powers of the first cube in label order are $P=(0,1,T,2,T+1,2T,3,T+2,2T+1,3T)$. First form the ratios from its internal heights $I_i=m_i\prod_{j\ne i,\,0\le j<10}|P_i-P_j|$ alone. Direct multiplication gives

$$
 A_{\rm in}-1=\frac{10T(7T^2-T+10)}{(T-3)(T-2)(2T-1)(3T-2)},\qquad
 B_{\rm in}-1=\frac{5(14T^2-41T+32)}{6(T-3)^2(2T-3)} .
$$

Both are positive when $T>3$. Each of the 20 external powers $z$ contributes the following respective distance ratios to $A$ and $B$ on the intervals $3<z<T$ and $z>T+2$:
$$
 f_1(z)=\frac{z(z-T-2)}{(z-T)(z-2)}
       =1-\frac{2T}{(z-T)(z-2)},\qquad
 f_2(z)=\frac{(z-T-1)(z-2)}{(z-T)(z-3)}
       =1-\frac{T-2}{(z-T)(z-3)} .
$$
Write $(n_1,d_1)=(2T,2)$ and $(n_2,d_2)=(T-2,3)$. For $3<z\le3a<T$, the two factors $T-z$ and $z-d_k$ are bounded above by $T-3$ and $3a-d_k$. Therefore $f_k(z)\ge \ell_k=1+n_k/((T-3)(3a-d_k))$. For $z>T+2$, both $f_k$ are positive and increasing because $(z-T)(z-d_k)$ increases.

| External monomials | Number | Lower bound for their individual factors |
|---|---:|---|
| From $p,q$ alone | 4 | $\ell_k$, since $3<z<3a$ |
| One $r$ and two from $p,q$ | 3 | $f_k(3(T+1)/2)$ |
| At least two $r$ | 3 | $f_k(3T)$ |
| Three $a$ | 1 | $f_k(3a)$, exactly |
| Two $a$ and one from $b,c$ | 2 | $f_k(T+2a)$ |
| One $a$ and two from $b,c$ | 3 | $f_k(2T+a)$ |
| From $b,c$ alone | 4 | $f_k(3T)$ |

For the one-$r$ row, $p+2r>3T$ gives $2p+r>3(T+p)/2>3(T+1)/2$. For the remaining right-hand rows use $p+2r>3T$ and $b>T$. All four right-hand evaluation points exceed $T+2$. Thus the product of the 20 external factors in ratio $k$ is at least
$$
 L_k=\ell_k^4\, f_k(3a)\, f_k(3(T+1)/2)^3\,f_k(3T)^7\,
                     f_k(T+2a)^2\, f_k(2T+a)^3.
$$

## Exact positivity certificate and conclusion

Set $a=1+u$ and $T=3a+v$. The ordering implies $u,v>0$. Clearing the positive denominators and expanding over the integers gives the following exact certificate. Each count lists nonzero monomials with a positive coefficient. All negative coefficient counts are zero.

| Rational difference | Numerator before cancellation (Python) | Reduced numerator (PARI/GP) | Reduced denominator (PARI/GP) |
|---|---:|---:|---:|
| $L_2-1$ | 799 | 799 | 617 |
| $L_1L_2-1$ | 3,014 | 944 | 756 |

A nonzero polynomial with nonnegative coefficients is positive when $u,v>0$. Hence $L_2>1$ and $L_1L_2>1$. Multiplying by the positive internal contributions gives **$B>1$ and $AB>1$**. Since $t>s>0$,
$$
 A^sB^t=(AB)^s B^{t-s}>1 .
$$
This contradicts the two necessary projected inequalities. Every input sign assignment in this ordering therefore gives at most 27 positive roots. For the two assignments with 28 sign changes, the number of positive roots counted with multiplicity must be even, giving the stated bound of 26.

The integer support $(0,513,2575),(514,515,3606),(516,2576,2577)$ has the same strict order and $A<1$. The Python replay verifies this directly by rational arithmetic. The proof above applies to all gaps preserving this ordering. A collision or an exchange of labeled powers is outside its scope.

## Replay

Run in this directory. The standard-library Python checker checks the sign masks, projected signs, cancellation, internal heights, same-order example, and both polynomial inequalities. The separate PARI/GP script uses native rational functions to check the two external inequalities after cancellation.

~~~sh
python3 -I verify_first_order.py
gp -fq -s 256M verify_first_order.gp
~~~

[Python checker](verify_first_order.py) · [PARI/GP checker](verify_first_order.gp) · [Comparison of the three orderings](README.md)
