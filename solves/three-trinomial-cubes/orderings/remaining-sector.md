# Four Rolle tests beyond T = 4

For the ordering represented by $(0,1,12),(2,13,14),(3,15,16)$, at least one of the four Rolle products exceeds one throughout **$3<T\le131/10$**. A nonzero sum of the three cubes has at most 27 positive roots counted with multiplicity on these supports. The argument also excludes three regions with no upper bound on $T$. A later [exact counterexample at $T=150000$](four-test-counterexample.md) establishes that these four tests do not cover the full ordering.

Write the supports as $(0,s,1),(a,1+h,1+k),(b,1+\ell,1+m)$ with $s=1/T$. The ordering condition is $0<s<a<b<1/3$ and $0<h<k<\ell<m<(1-b)/2$. Translation and positive scaling preserve the signs of the log products. The two sign assignments capable of 28 coefficient changes give alternating signs for all seven projected triples. Each paired product is independent of coefficient magnitudes and must be at most one if there are 28 positive roots. [Projection proof](first-order-proof.md#the-two-rolle-inequalities) · [Order, sign checks and four products](four-test-region.md)

Any common failure outside the previously certified interpolation region must satisfy **all** of
$$
 T>131/10,\qquad 8h+9s<7/10,\qquad a<5/32,\qquad 24m>a-s .
$$

## Removing the six free exponents from the first-test bound

Write $I$ for $A_0B_0^{1/s}$ using only the first cube's ten powers. The [internal factors](four-test-sector.md) are explicit. An external power $x$ multiplies these two factors by
$$
 f_A(x)=1-\frac{2s}{(x-1)(x-2s)},\qquad
 f_B(x)=1-\frac{s(1-2s)}{(x-1)(x-3s)} .
$$
Both are increasing to the right of $1+2s$. For an external cube with least exponent $r$, only its pure power $3r$ lies on the left. The other nine exceed $1+2s$. Each of the two upper inputs may therefore be decreased for a lower bound.

Define $G(s,r,H,D)$ as half of $\log I$ plus the sum of $\log f_A(x)+s^{-1}\log f_B(x)$ over the ten labeled powers of the cube with inputs $(r,1+H,1+H+D)$. Count coincident powers separately when taking this lower bound. The normalized log of $R_1$ is the sum of the two actual $G$ values. In fact its infimum at fixed $s$ over the entire ordering equals $2\inf_{s<r<1/3}G(s,r,0,0)$. To approach any value in that infimum, take $a,b$ tending to $r$ with $a<b$ and four distinct upper offsets tending to zero in order.

The following inequalities use natural logs. The exact Python replay subdivides only two coordinates, $s$ and the position of $r$ in its interval. The last column counts accepted rectangles.

| Range of $s$ | Restrictions on $r,H,D$ | Certified lower bound for $G$ | Rectangles |
| --- | --- | --- | ---: |
| $[25/323,1/4]$ | $H=D=0$, all $r$ | $>0$ | 7,772 |
| $(0,7/90]$ | $H=7/80-9s/8,\ D=0$, all $r$ | $>0$ | 10,845 |
| $(0,7/90]$ | $r\ge5/32,\ H=D=0$ | $>0$ | 83 |
| $[10/131,25/323]$ | $H=D=0$, all $r$ | $>-1/12$ | 3,611 |
| Same | $r-s\le1/40,\ H=D=0$ | $>1/12$ | 94 |
| Same | $H=0,\ D=1/240$, all $r$ | $>1/12$ | 2,046 |

Here “all $r$” means $s<r<1/3$. The checker bounds rational factors before applying a directed integer lower bound for the logarithm. The function $\log(1+sc)/s$ decreases with $s$ and increases with $c$ whenever $1+sc>0$. This removes the apparent singularity at $s=0$. Near $r=s$, two copies of $f_B(3r)$ are multiplied by the two factors $f_A(1+2r)$ before taking bounds. Their factors $r-s$ cancel. Every accepted rectangle proves its claimed inequality on the whole rectangle intersected with the strict domain.

The first three rows, together with the known $T\le4$ proof, establish the first-test bound through $T=323/25=12.92$ and in the two indicated unbounded sectors. In $323/25\le T\le131/10$, the last three rows imply that $R_1\le1$ requires **both** $a-s>1/40$ and $m<1/240$. The better lower bound then fails to apply to either external cube. The next argument treats exactly this case.

## Comparing the second and third cubes at finite gaps

Put $d=k-h$, $L=\ell-h$, $f=m-\ell$, $g=b-a$ and $M=g+2L$. For either cube let $r$ be its least input, $u$ its smaller upper offset and $w$ the difference between the two upper inputs. Its four highest powers are $U_j=3+3u+jw$ for $j=0,\ldots,3$. Its three powers with two upper inputs are $V_j=2+r+2u+jw$ for $j=0,1,2$. Put $S=1+u+w-r$. In terms of the full heights, the normalized product is
$$
\frac{\log R}{w}=\log\frac{H_{V_0}H_{U_3}}{H_{V_2}H_{U_1}}
+\frac{S}{w}\log\frac{H_{U_1}H_{V_1}}{H_{U_0}H_{V_2}} .
$$
Heights here are indexed by their powers. The multinomial factor times the within-block distance product is constant within each block.

Keep the distances between the two $U$ blocks and between the two $V$ blocks. Call their contributions to the two ratios $A_i,B_i$ for cube $i$. Directly from the block spacings,
$$
\begin{aligned}
A_2&=\prod_{j=0}^2\frac{M+jf}{M+jf-2d}
      \prod_{j=0}^3\frac{3L+jf-3d}{3L+jf-d},&
B_2&=\prod_{j=0}^3\frac{3L+jf-d}{3L+jf}
      \prod_{j=0}^2\frac{M+jf-d}{M+jf-2d},\\
A_3&=\prod_{j=0}^2\frac{M-jd}{M+2f-jd}
      \prod_{j=0}^3\frac{3L+3f-jd}{3L+f-jd},&
B_3&=\prod_{j=0}^3\frac{3L+f-jd}{3L-jd}
      \prod_{j=0}^2\frac{M+f-jd}{M+2f-jd}.
\end{aligned}
$$
Choose cube 2 if $g\le g_*=\min(L/4,L-d)$ and cube 3 otherwise. For the selected cube **$B_i>1$ and $A_i B_i^2>1$**. For cube 2 both ratios decrease with $g$, and for cube 3 they increase. It suffices to check all four inequalities at $g=g_*$. Write $K=L-d$. In the branch $d\le3K$ substitute $(d,K,f)=(3x,x+z,y)$. In the other branch substitute $(3x+z,x,y)$. Here $x,y>0$ and $z\ge0$. The GP checker clears the positive denominators. All eight numerator differences have nonnegative coefficients and are strictly positive even at $z=0$. Since $S/w>3$, the contribution kept so far is positive.

The power 3 from the first cube lies below the selected $U$ block and contributes at least $S/(3u+w)$ to the normalized log through the second ratio, by $\log(1+t)\ge t/(1+t)$. Every remaining external point lies below the selected $U$ block after the paired $U$ interactions are removed, and contributes positively there. At the $V$ block, points to its right give positive contributions. Each remaining point $z<V_0$ costs at most $(S+2w)/(V_0-z)$, by $\log(1+t)\le t$. There are fifteen such points. Six are below 1, seven are at most $1+2b+m$, and the final two are $2,2+s$. Consequently the selected test excludes 28 whenever
$$
(3u+w)(1+2w/S)
\left(\frac6{1+r}+\frac7{1+r-2b-m}+\frac1r+\frac1{r-s}\right)<1
$$
provided the displayed denominators are positive.

For the remaining strip $a-s>1/40,\ m<1/240,\ 10/131\le s\le25/323$, the four summands are less than $6,17,10,40$ respectively. Also $3u+w\le3m<1/80$ and $1+2w/S<81/80$ since $S>2/3$. Thus the left side is less than $73\cdot81/80^2<1$. This completes the uniform bound through $T=131/10$.

For the unbounded sector $24m\le a-s$, put $v=a-s<1/3$. Multiplying the parenthesis by $v$ bounds it above by $7/2+7/(2-1/24)$, using $r\ge v$, $r-s\ge v$ and $b<1/3$. The two prefactors satisfy $3u+w\le3v/24$ and $1+2w/S<1+1/24$. Their combined bound is strictly below one. This argument holds with arbitrarily small gaps and no degree cutoff.

## An exact witness at T = 12.93

The integer supports
$$
(0,100000,1293000),\quad (144995,1293001,1293002),\quad
(145005,1293003,1293004)
$$
preserve all 30 labeled powers in strict order. They give **$R_1<1,\ R_2<1,\ R_3<1,\ R_4>1$**. Here the fourth test genuinely supplies the exclusion. The GP replay compares integer powers for the first two tests, clearing the denominator 100 in $T=1293/100$. For the last two it compares $B$ and $AB^{128}$ with one and verifies that the actual exponent exceeds 128.

Run both from this directory. The Python script uses the existing sibling file for its directed-log implementation.

~~~sh
python3 -I verify_remaining_sector.py
gp -fq -s 128M verify_remaining_sector.gp
~~~

[Python interval checker](verify_remaining_sector.py) · [Exact polynomial and witness checker](verify_remaining_sector.gp)
