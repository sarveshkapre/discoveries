# The diagonal walk has strictly increasing ratios

William J. Wang's [A339390](https://oeis.org/A339390) (2 December 2020,
[record used](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A339/A339390.seq)) counts paths from
the origin to $(n,n,n)$ with the three positive unit coordinate steps
and the two diagonal steps $(1,1,1),(2,2,2)$. Wang observed growth of
the ratios toward about 30.

**Theorem.** If $a_n$ counts these paths and $r_n=a_{n+1}/a_n$, then
$r_0 < r_1 < \cdots$ and $r_n\to x$, where

$$
(x^2-x-1)^3=27x^5,\qquad 29.9944461345\le x\le29.9944461346.
$$

More precisely, for every $n\ge1$,

$$
0\le r_n-\frac{n}{n+1}x\le\frac{12}{(n+1)^2}.
$$

The uniform error bound is useful here. A leading asymptotic for the
counts alone would leave the signs of the successive differences open.

## From walks to Heinz's recurrence

Write $u=1-z-z^2$, $w=z/u^3$, $H(w)=\sum_{k\ge0}(3k)!\,w^k/(k!)^3$.
Removing the diagonals leaves $k$ steps of each axis type. At each of
the $3k+1$ gaps we may insert any string of diagonal steps, of series
$1/u$. Thus the ordinary generating function is $F(z)=H(w)/u$.

Here are details for checking the recurrence given by Alois P. Heinz
on 5 December 2020. Put $D=z\,d/dz$, $E=w\,d/dw$. The coefficient
quotient gives $E^2H=3w(3E+1)(3E+2)H$. Put $V=u^3-27z$, $T=u-3Du$,
$B=uV$. Since $Dw/w=T/u$, write $D^r F=(A_r H+C_r EH)/B^{r+1}$,
starting with $(A_0,C_0)=(V,0)$. The product rule gives

$$
\begin{aligned}
 A_{r+1}&=BDA_r-(r+1)(DB)A_r+6zTC_r,\\
 C_{r+1}&=BDC_r-(r+1)(DB)C_r+TVA_r+27zTC_r.
\end{aligned}
$$

Let $p_0(t)=(3t-4)(3t-7)t^2$ and $p_1,\ldots,p_6$ be the six
signed right-hand coefficients in Heinz's formula, transcribed in
`A339390.lean` and `check_paths.py`. Substituting the displayed pairs into

$$
p_0(D)F-\sum_{j=1}^6 z^j p_j(D+j)F
$$

gives zero in both components. Specifically, for $U=A,C$ separately
the integer polynomial
$\sum_{j=0}^6 s_j z^j\sum_{r=0}^4 [t^r]p_j(t+j)\,B^{4-r}U_r$
is zero, with $s_0=1$ and $s_j=-1$ otherwise. The function
`annihilator` checks these two polynomial identities by exact convolution.
Extracting $[z^n]$ proves $p_0(n)a_n=\sum_{j=1}^6p_j(n)a_{n-j}$ for
$n\ge6$. All counts are positive by the axial paths. Direct enumeration
gives the first ten terms used in `seed`.

## Controlling every ratio

Take a root $x$ in the stated interval by opposite signs at its
endpoints. Put $v=1/x$. Expansion gives $x=30-5v^2+3v^4+v^5$.
Set $b_n=na_n$, $q_n=b_n/b_{n-1}$ for $n\ge2$ and $M_n=n(n-1)$.
We show

$$
0\le M_n(q_n-x)\le12.
$$

The initial terms settle $2\le n\le9$. For $n\ge10$ put
$L_i=b_{n-1-i}/b_{n-1}$ for $0\le i\le5$. The recurrence becomes

$$
M_n(q_n-30+5L_2-3L_4-L_5)=\sum_{j=1}^6 e_j L_{j-1},
$$

where $d=(30,0,-5,0,3,1)$ and
$e_j=M_n(p_j(n)/((3n-4)(3n-7)n(n-j))-d_j)$.
We have $6\le e_1=(19n-26)/(3n-4)\le7$ and $|e_j|\le20$
for all other $j$. After clearing positive denominators, each comparison
has nonnegative coefficients in $n-10$ (`coefficients`).

By induction all the previous five $q_k$ are at least $x$, and
$M_n(q_k-x)\le60$ since $M_n\le5M_k$. Thus $0<L_i\le v^i$.
Also $0\le M_n(v^i-L_i)\le1/8$. Indeed this starts at zero, and
with $k=n-1-i$ the next error times $q_k$ equals

$$
M_n(v^i-L_i)+v^{i+1}M_n(q_k-x)\le1/8+60/29 < 29/8.
$$

Now $M_n(q_n-x)$ differs from $e_1$ by at most
$5\cdot20/29+(5+3+1)/8 < 5$. This closes the induction.
Rescaling gives the stated estimate and hence the limit, which also
forces uniqueness of the bracketed root. The difference of consecutive
central estimates is $x/((n+1)(n+2))>12/(n+1)^2$. Finally
$r_0=7<116/7=r_1$.

## Reproduction and scope

Run from this directory with the pinned Lean toolchain and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_paths.py
```

`PathRatio.path_ratios` proves the theorem for positive counts with
the first ten values and the original Heinz recurrence. `normalize`
proves the change of variables. `estimate` gives the uniform error
for the normalized data. The generating-function argument is written,
with the exact polynomial check in Python outside Lean. A separate
three-dimensional dynamic program checks the first 49 counts.
Passing a local copy of [Heinz's table](https://oeis.org/A339390/b339390.txt)
as an argument checks all 680 entries against the recurrence and ratios.

## Attribution and comparison

[Wang and Yang's project](https://github.com/williamjwang/3D-Lattice-Paths)
provides the background. Heinz supplied the generating function and
recurrence. [Irvine's code](https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a339/A339390.java) implements
the recurrence. General diagonal asymptotics suggest the limiting
equation. The claim here includes strict increase from the first term.
A 28 December 2026 search by identifier, initial terms, allowed steps,
ratio and log-convexity found no previous proof of that claim.
Historical priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
proof, formalization and checks.
