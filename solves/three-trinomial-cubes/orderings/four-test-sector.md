# A uniform sector excluded by the first product

Normalize the first trinomial to $(0,1,T)$. We prove $R_1>1$ for $3<T\le4$ in the entire strict ordering represented by $(0,1,12),(2,13,14),(3,15,16)$. In the normalization $(0,s,1)$ this means $s\ge1/4$. [Ordering, sign checks and replay](four-test-region.md)

Use the height ratios
$$
A=\frac{H_0H_7}{H_2H_3},\qquad B=\frac{H_4H_3}{H_2H_6}.
$$
The two retained triples $(0,2,4)$ and $(3,6,7)$ give the necessary condition $R_1=AB^T\le1$ for 28 positive roots. Translation and positive scaling of exponents preserve this comparison.

First use only the ten powers of the first cube in the heights, giving $A_0,B_0$. Direct multiplication gives
$$
A_0=1+\frac{10T(7T^2-T+10)}{(T-3)(T-2)(2T-1)(3T-2)},\qquad
B_0=1+\frac{5(14T^2-41T+32)}{6(T-3)^2(2T-3)}.
$$
In this range $A_0>32$ and $B_0>16$. Substitute $T=(4+3z)/(1+z)$ for $z\ge0$. After subtracting 32 and 16 and clearing the respective positive denominators, the numerators are $2100z^4+9245z^3+13771z^2+7192z+380$ and $175z^3+740z^2+755z+10$.

An external power $x$ contributes the two factors
$$
f_A(x)=\frac{x(x-T-2)}{(x-T)(x-2)},\qquad
f_B(x)=\frac{(x-T-1)(x-2)}{(x-T)(x-3)} .
$$
Both are positive on the intervals used below and increasing on $x>T+2$. Indeed there they equal $1-2T/((x-T)(x-2))$ and $1-(T-2)/((x-T)(x-3))$.

Consider either external cube. Its least input exponent is $r$ with $1<r<T/3$, and both larger inputs exceed $T$. Write $u=r-1$ and $v=T-3r$, so $u,v>0$ and $3u+v=T-3\le1$. Its ten expanded powers give these lower bounds.

| Powers | Count | Lower bound for $f_A$ | Lower bound for $f_B$ |
| --- | ---: | ---: | ---: |
| $3r$ | 1 | $4/v$ | $(1+v)/(3uv)$ |
| Two least inputs and one larger input | 2 | $3u/4$ | $2/3$ |
| At least two larger inputs | 7 | $2/3$ | $9/10$ |

For the first row, $3r\le4$ gives $3r/(3r-2)\ge2$, and $f_B(3r)=(1+v)(1+3u)/(3uv)$. For the second, evaluate $f_A$ at $T+2r$ to get a lower bound of $u/r\ge3u/4$, and $f_B$ at $T+2$ to get $T/(2(T-1))\ge2/3$. For the last row use $x>2T+1$. The two comparisons there reduce to $2T^2-5T-1>0$ and $2T^2-10T+18>0$ for $T>3$.

Let $A_e,B_e$ be the products over this cube. Multiplying the rows gives
$$
A_e>\frac{u^2}{8v},\qquad B_e>\frac{1+v}{15uv}.
$$
Since $12uv\le(3u+v)^2\le1$ and $v/(1+v)\le1/2$, we have $B_e>12/15$ and $uv^4/(1+v)^3\le1/96$. Thus
$$
A_e B_e^3>\frac{96}{8\cdot15^3}.
$$
Applying these bounds to both external cubes gives $B>16(12/15)^2>1$ and
$$
AB^3>32\cdot16^3\left(\frac{96}{8\cdot15^3}\right)^2>1.
$$
Therefore $AB^T>1$ throughout the sector. This excludes 28 positive roots, counted with multiplicity, for every allowed choice of exponents and coefficients there.
