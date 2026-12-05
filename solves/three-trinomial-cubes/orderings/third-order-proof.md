# A positive-root bound for one complete exponent ordering

**Proposition.** Let three real trinomials have the same strict order of their 30 labeled cubic monomials as the supports $(0,21,22)$, $(3,18,19)$, $(6,15,16)$. Their nonzero sum of cubes has at most **27 positive roots counted with multiplicity**, with no upper bound on the input exponents or their gaps. For the two coefficient sign assignments that give 28 sign changes, the bound improves to 26 by Descartes’ parity rule. Whether some other ordering can attain 28 remains open.

## Two necessary inequalities

Label each cube's monomials $aaa,aab,aac,abb,abc,acc,bbb,bbc,bcc,ccc$ by the local indices 0 through 9, with $a,b,c$ in increasing input exponent. Add offsets 0, 10 and 20 for the three cubes. A zero input coefficient leaves at most 24 terms. When all nine are nonzero, the 30 signs depend only on the input signs and the order. Direct enumeration of all 512 assignments gives just two with at least 28 changes, masks 154 and 357, global opposites. For either mask the triples $(24,25,29)$ and $(23,26,27)$ both have alternating signs after differential elimination. The checker verifies both claims on the representative. They persist throughout the order.

For retained powers $a<b<c$, eliminate every other power $d$ using $xP'-dP=x^{d+1}(P/x^d)'$. Each operation loses at most one positive root counting multiplicity. If the original has 28, the projected trinomial has at least one. Write its coefficients, up to a common sign, as $U,-V,W$ with $U,V,W>0$. Divide by $x^b$ and minimize $Ux^{a-b}+Wx^{c-b}$. With $p=b-a$ and $q=c-b$ the result is

$$
V^{p+q}p^p q^q\ \ge\ U^q W^p(p+q)^{p+q}.
$$

At label $i$ let $E_i$ be its power, $m_i$ its multinomial coefficient and $\alpha_i$ its vector of input multiplicities. Write $H_i=m_i\prod_{j\ne i}|E_i-E_j|$ and let $y$ be the nine log input magnitudes. Factoring the three differences between retained powers out of the heights rewrites the inequality as a weighted sum of $\log H_i+\alpha_i\cdot y$ with weights $(q,-p-q,p)$ that must be nonpositive.

Reflect every input exponent about the largest exponent $M$ by $e\mapsto M-e$, then subtract the smallest exponent of the selected third trinomial from all inputs. Reflection sends $P(x)$ to $x^{3M}P(1/x)$. Translation multiplies by a monomial. Both preserve positive-root multiplicities. The selected input exponents are now $0,s,t$ with $t>3s>0$. In local labels the triples become $(0,2,4)$ and $(3,6,7)$, with weights $(s,-s-t,t)$ and $(t-s,-t,s)$. Their weighted multiplicity vectors add to zero. Thus 28 roots would require

$$
R_1^s R_2^t\le1,\qquad R_1=\frac{H_0H_7}{H_2H_3},\qquad R_2=\frac{H_4H_3}{H_2H_6}.
$$

## Why both ratios exceed one for all gaps

Each ratio factors into three positive ratios. One uses the selected cube's multinomial coefficients and internal distances. Each other cube contributes only its ten distances to each selected power. No distance between the two other cubes occurs. We prove that each separate factor exceeds one.

Write either other reflected and translated input triple as $(-A,-B,t+C)$ with $A>B>0$. Its largest cubic power with no copy of $t+C$ is negative. Its three powers with one copy lie strictly between $3s$ and $t$. Its smallest power with two copies exceeds $2t+s$. These comparisons follow from the strict order alone. In the reflected representative, for instance, the selected input is $(0,1,10)$ and the others are $(-6,-5,16)$ and $(-3,-2,13)$. Each comparison is between two labeled powers.

Introduce the positive variables

$$
X=A-B,\quad Y=2B-C,\quad Z=2C-A-s,\quad W=t-3s-2X-Y .
$$

Indeed $Y=t-(t+C-2B)$, $Z=(2t+2C-A)-(2t+s)$ and $W=(t+C-2A)-3s$. Conversely,

$$
3B=Z+X+2Y+s,\qquad A=B+X,\qquad C=2B-Y,\qquad t=3s+2X+Y+W .
$$

For the internal contribution one may take the variables from either other cube. Scaling all powers by three clears denominators and leaves the ratios unchanged.

For selected powers $P_i$ and the ten powers $O_j$ of one other cube put

$$
I_i=m_i\prod_{j\ne i}|P_i-P_j|,\qquad D_i=\prod_j|P_i-O_j|.
$$

Every relevant difference is a linear form in $s,X,Y,Z,W$. The checker verifies that all coefficients of each such form are nonnegative or all nonpositive. Taking its absolute value therefore gives a polynomial throughout the positive orthant. Expanding the four differences below over the integers gives the following counts. All other coefficients are zero.

| Difference | Degree | Positive coefficients | Negative coefficients |
|---|---:|---:|---:|
| $I_0I_7-I_2I_3$ | 18 | 455 | 0 |
| $I_4I_3-I_2I_6$ | 18 | 455 | 0 |
| $D_0D_7-D_2D_3$ | 20 | 8,545 | 0 |
| $D_4D_3-D_2D_6$ | 20 | 8,545 | 0 |

All four are strictly positive for positive parameters. Apply the two external comparisons to each other cube separately and multiply by the corresponding internal ratio. This gives $R_1>1$ and $R_2>1$, contradicting the necessary inequality. A collision of powers lies on the boundary and belongs to a different ordering.

## Replay

Run the following from this directory. The Python checker (3.9+) verifies the sign assignments, both projected sign triples, the symbolic cancellation and the four polynomial expansions. The optional PARI/GP script independently expands the four polynomials with native symbolic arithmetic. Both reproduced the coefficient counts on December 3, 2026.

~~~sh
python3 -I verify_third_order.py
gp -fq -s 256M verify_third_order.gp
~~~

[Python checker](verify_third_order.py) · [PARI/GP checker](verify_third_order.gp) · [Original order comparison](README.md)
