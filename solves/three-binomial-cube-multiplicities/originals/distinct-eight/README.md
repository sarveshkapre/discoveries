# Multiplicity in two families of three cubed binomials

For a nonzero real polynomial that is a weighted sum of three cubed binomials, the general maximum multiplicity at a positive root is between seven and nine. NathanNT's manuscript records an exact exclusion of orders eight and nine for input exponent span at most 32. Aargau proved the general upper bound. maxkieff proved the common-root polynomial bound and gave a sharp example. The results below address two families at arbitrary span. [Manuscript at the inspected revision](https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex) · [Original discussion and examples](https://github.com/open-goat/pequalnp-proofs/discussions/21999)

| Family | Result |
| --- | --- |
| All three input exponent pairs have the same midpoint; arbitrary real coefficients and exponents | Every positive root has order at most seven. maxkieff's polynomial attains seven. If all active inputs are nonzero at the root, the bound improves to six, attained with real exponents. |
| Two weighted cubes exchanged by reflection about the root in logarithmic coordinates, plus a fixed even cube; rational exponents, all inputs nonzero | A nonzero sum has order at most six. |
| The same reflected family with real exponents | The maximum is eight. An algebraic example attains it with three distinct tilted means. Evenness and the known general upper bound of nine give the upper bound. |

## Common exponent midpoint

Write the exponents of input $i$ as $m-h_i,m+h_i$. At a positive root $r$, substitute $x=r e^y$ and remove the common nonvanishing factor $e^{3my}$ from the sum. These changes preserve the order of vanishing. For an input nonzero at $r$, absorb its value cubed and its weight into a real mass $W_i$. The normalized binomial becomes

$$
B_i(y)=\cosh(h_i y)+t_i\sinh(h_i y),\qquad a_i=h_i t_i,\qquad v_i=h_i^2.
$$

In this note $a_i$ is the mean of the two exponents weighted by their signed coefficients after shifting the common midpoint to zero. The first derivative of the normalized cube is $3a_i$. The derivatives of orders zero through six at zero are

$$
1,\;3a,\;3v+6a^2,\;21av+6a^3,\;21v^2+60a^2v,\;
183av^2+60a^3v,\;183v^3+546a^2v^2.
$$

Suppose all three inputs and their weights are nonzero. Order at least seven requires sums of these derivatives weighted by $W_i$ to vanish. The first two conditions read $\sum W_i=\sum W_i a_i=0$. If exactly two means coincide, these force the third mass to vanish. If all three means coincide, the even derivatives of orders zero, two and four give $\sum W_i=\sum W_i v_i=\sum W_i v_i^2=0$. Grouping by $v_i$ and using the Vandermonde determinant shows that each group has total mass zero. The normalized binomial is determined by $a_i,v_i$, so the sum is identically zero. With at most two active nonvanishing terms, the first three derivatives likewise force cancellation.

It remains to consider distinct $a_i$. Put $s=\sum a_i$, $u=\sum_{i<j}a_i a_j$, $w=\prod a_i$, and $F(X)=X^3-sX^2+uX-w$. Up to a common nonzero factor, $W_i=1/F'(a_i)$. By Lagrange interpolation the weighted sum of a polynomial $P(a_i)$ then equals the coefficient of $X^2$ in the remainder of $P(X)$ modulo $F(X)$. This is the second divided difference.

Interpolate $v_i$ as a quadratic in $a_i$. The second and third derivatives force this quadratic to be $v(X)=-2X^2+(12s/7)X+b$. The fourth and fifth force

$$
b=\tfrac32u-\tfrac9{14}s^2,\qquad w=\tfrac{27}{119}su-\tfrac{36}{833}s^3 .
$$

The sixth derivative now has second divided difference

$$
-\frac{540}{5831}(15s^2-49u)(57s^2-119u).
$$

The first factor being zero makes $F(X)=(X-s/7)(X-3s/7)^2$, incompatible with distinct means. The second gives $u=57s^2/119$, whereas for distinct real means $u<s^2/3$, as follows by summing the three squared pairwise differences. This proves the upper bound of six in the all-nonvanishing case.

Six is attained with real exponents. Take $s=1,u=3/10$ and let the $a_i$ be the three roots of $F(X)=X^3-X^2+3X/10-207/8330$. Set $v_i=-2a_i^2+12a_i/7-27/140$, $h_i=\sqrt{v_i}$, $t_i=a_i/h_i$ and $W_i=1/F'(a_i)$. Rational Sturm counts put the three roots in $(.136,.137),(.366,.367),(.496,.497)$, with each $v_i>0$ and $v_i\ne a_i^2$. All three binomials have two active exponent terms. Their first six weighted moments of orders 0 through 5 vanish by construction. The displayed sixth derivative is nonzero. Attainment of six by integer exponents in the all-nonvanishing common-midpoint family was not tested.

For the remaining cases discard any zero weights or identically zero inputs. Two or more vanishing inputs cannot cancel a single nonvanishing value at the root. If exactly one vanishes and two do not, the other two have opposite masses. Their first and second derivatives force equal $a_i$ and equal $v_i$. They cancel identically, leaving a single vanishing cube of order three. If all active binomials vanish, each becomes a multiple of $\sinh(h_i y)$. For order eight the derivatives at orders three, five and seven require the three sums of the form $\sum C_i h_i^3(h_i^2)^j$, for $j=0,1,2$, to vanish. Grouping equal nonnegative halfwidths and applying Vandermonde shows the sum is identically zero.

maxkieff's earlier witness $2250(x^3-x^2)^3-125(x^4-x)^3+9(x^5-1)^3$ has all three midpoints $5/2$. Its quotient by $(x-1)^7$ takes the value 2925 at 1. This supplies sharpness for the full common-midpoint class.

## An exchanged pair of cubes and a fixed even cube

Use logarithmic coordinates centered at the root and remove a common exponential. Assume that reflection $y\mapsto-y$ exchanges two *weighted summands* and fixes the third. The summands are all nonzero at zero. Rescale $y$ by the positive halfwidth of one exchanged binomial. After normalizing input values and multiplying by a common constant, the sum is

$$
G(y)=\bigl[e^{zy/3}(\cosh y+t\sinh y)\bigr]^3+
\bigl[e^{-zy/3}(\cosh y-t\sinh y)\bigr]^3-2\cosh(cy)^3 .
$$

The multiplier $-2$ follows from $G(0)=0$. The three normalized input values are all 1, including when $t$ is outside $[-1,1]$. The tilted means are $z/3+t,-z/3-t,0$. If the original exponent pairs are rational, then $z$, the ratio of three times a midpoint displacement to a halfwidth, is rational. If the exchanged binomials are both monomials, their normalized summands are $e^{zy},e^{-zy}$ before the central cube is subtracted. Matching moments two and four then forces $z=c=0$.

For the first cube define

$$
M_n(z,t)=\frac18\sum_{k=0}^3 {3\choose k}(1-t)^{3-k}(1+t)^k(z+2k-3)^n.
$$

The sum $G$ is even. Through order seven its only nontrivial conditions are $M_2=3c^2$, $M_4=21c^4$ and $M_6=183c^6$. Write $p=3M_4-7M_2^2$, $q=9M_6-61M_2^3$. Their resultant in $t$ is

$$
-3851755393646592\,(z-3)^4z^4(z+3)^4 f(z),
$$

where

$$
f(z)=145z^{12}-990z^{10}-7344z^8+48915z^6+115965z^4-679050z^2-16875.
$$

The polynomial $f$ has no rational zero. Its values modulo seven at the seven residues are $2,4,5,2,2,5,4$, and its leading coefficient is invertible modulo seven, so a reduced rational root would have invertible denominator there. At $z=-3,0,3$ the monic gcds of $p,q$ in $t$ are $t-1,t^2,t+1$, respectively. At the two endpoints $G$ is the identically zero constant after imposing the second moment. At $z=t=0$, the second moment gives $c^2=1$ and $G$ also vanishes identically. Every nonzero rational-exponent sum of this form thus has order at most six. This does not cover functions whose total happens to be even through cancellations between non-reflected summands.

## Order eight over the reals with three nonzero inputs

Let $z$ be the unique real root of $f$ in $(2.03548,2.03549)$. In the number field $K=\mathbb Q[z]/(f)$, the gcd of $p,q$ in $t$ is linear. Let $t$ be its root and set $c=\sqrt{M_2(z,t)/3}$. These definitions specify real algebraic numbers. The script verifies the moment equations in $K$, counts the roots in the indicated interval using Sturm's theorem and checks the following strict signs there by rational arithmetic:

$$
c^2>0,\qquad z+3t<0,\qquad t+1<0,\qquad M_8(z,t)-1641c^8<0 .
$$

Consequently all three inputs are genuine nonvanishing binomials with distinct tilted means, and the corresponding $G$ has **exact order eight** at zero. Numerically $z\approx2.035483$, $t\approx-1.210379$, and $c^2\approx0.383687$. The obstruction to order eight in the polynomial problem cannot follow solely from real moment identities and the three means being distinct. NathanNT's earlier order-nine signomial has three vanishing inputs and its input midpoints are $1/3,-1/3,0$. [Earlier construction](https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex#L425)

## Replay

From this directory run `gp -fq check.gp`. The checked run with PARI/GP 2.17.4 returned four PASS lines. It uses exact polynomial arithmetic, a resultant, finite-field evaluation, a number-field gcd and rational Sturm counts. The script has no network or file inputs. The derivation and computations have not been formalized in Lean.

A [second checker](independent-taylor.gp) forms ordinary Taylor coefficients by convolution. It reproduces the common-midpoint obstruction using divided differences at three independent variables. For the reflected example it eliminates the displacement first and isolates the tilt as a root of a different polynomial. Both exact checks passed. Run `gp -fq independent-taylor.gp`.
