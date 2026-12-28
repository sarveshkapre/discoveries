# Cumulative decimal digit sums grow like $9n^2\log_{10}(n)/2$

Let $s(x)$ be the sum of the decimal digits of $x$. [OEIS A072921](https://oeis.org/A072921) begins $1,2,5,13,25,44$. Its rule is

$$
a_1=1,\qquad a_{n+1}=a_n+\sum_{j=1}^n s(a_j).
$$

**Theorem.** With natural logarithms,

$$
a_n=\frac{9}{2\log 10}n^2\log n+O(n^2\log\log n).
$$

This confirms the growth scale proposed by Benoit Cloitre in 2009. The leading constant is **1.9543251685…**. His numerical estimate of about 1.99 is quite close to the ratio at 100,000 terms.

| $n$ | $a_n$ | $a_n/(n^2\log n)$ |
| ---: | ---: | ---: |
| 1,000 | 13,200,691 | 1.9109957529 |
| 10,000 | 1,814,633,617 | 1.9702134163 |
| 100,000 | 229,275,157,792 | 1.9914587173 |
| 1,000,000 | 27,618,443,964,373 | 1.9990896354 |

## Why digit averaging works here

Put $x_i=a_{i+1}$ for $i\ge0$ and $V_n=\sum_{i<n}s(x_i)$. Then the slope $v_i=x_{i+1}-x_i=V_{i+1}$ is a strictly increasing integer, with increments bounded by the number of digits times nine. This gives two tools. On a short interval the sequence is close to an arithmetic progression. Also, the starting slopes of different intervals are distinct, so only a controlled number can be close to rationals of small denominator after rescaling.

We will prove that for most decimal places the mean digit among the first $N$ terms is $4.5+O(1/\log N)$, uniformly in the place. No independence of digits is assumed.

## 1. Scales and short windows

Let $N\ge1$, let $L$ be its number of decimal digits, let $r$ be the number of decimal digits of $L$ plus two, and put $K=10^r$. We have $K\ge100L$ and $9(2L+2r)\le K$.

Through $i\le2N$ we have

$$
x_i\le1+Ki^2<10^{2L+2r},\qquad V_i\le Ki.
$$

Indeed the second inequality for $x_i$ follows from $N<10^L$ and $K\ge100$. The digit bound then gives $V_{i+1}\le K(i+1)$ and $x_{i+1}\le1+K(i+1)^2$, closing the induction. Thus for $n<N$ and $0\le i<H\le N$,

$$
0\le x_{n+i}-x_n-i v_n\le E,\qquad E=KH^2.
$$

For the decimal place $j$ counted from zero, write $w=10^j$ and $M=10w$. Discard the first and last $16r$ places in our range of $2L+2r$ places. For each remaining $j$, take $H=10^{\lfloor(j+1)/2\rfloor-r}$. These choices ensure

$$
K^6\le H,\qquad K^6H\le N,\qquad K^2H^2\le M\le10K^2H^2.
$$

In particular $E\le M/K$.

## 2. A hit count inside one window

Fix $n$. By Dirichlet approximation to $v_n/M$, choose integers $1\le q\le K$ and $p$ with

$$D=|qv_n-pM|\le M/K.$$

First suppose $D\ge T=K^2M/H$. To count occurrences of one digit $d$, split the indices $0\le i<H$ into residue classes modulo $q$. Within one class write $i=u+qt$ and attach the integer label

$$z_i=\lfloor x_{n+i}/M\rfloor-pt.$$

A hit has remainder in $[dw,(d+1)w)$. Subtract the near-linear formula at two hits in this class. The errors differ by at most $E$ and the remainders by at most $w$. With $C=E+w$,

$$
|M(z_i-z_{i'})-(qv_n-pM)(t-t')|\le C.
$$

Thus the labels have span at most $(DH/q+C)/M$. For any fixed label, the $t$ values have span at most $C/D$. An interval of length $b$ contains at most $b+1$ integers. The number of hits is therefore at most

$$
q\left(\frac{DH/q+C}{M}+1\right)\left(\frac{C}{D}+1\right)
\le H\left(\frac1{10}+\frac8K\right).
$$

For the last bound, expand the product as $H(C+D)/M+q(C/M+1)(C/D+1)$. Use $C/M\le1/10+1/K$, $D/M\le1/K$, $C/D\le H/K^2$ and $H\ge K^2$.

## 3. Exceptional slopes and moving the start

For exceptional starts $D<T$, we have $0\le v_n\le KN$. All possible numerators $p$ lie in an interval of length $(K^2N+2T)/M$. For each pair $(p,q)$, possible integer slopes lie in an interval of length at most $2T$. The slopes are distinct. Hence at most

$$
K\left(\frac{K^2N+2T}{M}+1\right)(2T+1)
\le 93N/K
$$

starts are exceptional. To check the constant, $1\le T\le M$, so the left side is at most $3K^5N/H+9K^3M/H$. Apply the three scale bounds in Section 1.

Sum the hit counts over all $N$ starts, allowing all $H$ terms to hit at an exceptional start. For each shift $i<H$ the shifted prefix loses at most $H$ hits compared to the original. Dividing the sum by $H$ therefore gives an upper bound of $N(1/10+102/K)$ for the original count, since $H\le N/K$.

Apply the bound with weights $d$, then $9-d$. Both sets of weights sum to 45. The total digit contribution of this place differs from $9N/2$ by at most $4590N/K$.

## 4. From the mean digits to the terms

Summing the place estimates, bounding each discarded contribution by $9N$ and using $9(2L+2r)\le K$ gives

$$|V_N-9NL|\le807Nr.$$

For $1\le i\le N$, the digit lengths satisfy $i(L-L_i)\le10N$, where $L_i$ denotes the length of $i$. Indeed $L-L_i\le10^{L-L_i}$ and $i<10^{L_i}$. Thus $|V_i-9iL|\le900Nr$ uniformly for $0\le i\le N$.

Finally $a_N=1+\sum_{i<N}V_i$ and $L-1\le\log_{10}N<L$. Summing and rounding out the constants gives the explicit bound

$$
\left|a_N-\frac9{2\log 10}N^2\log N\right|\le915N^2r.
$$

Since $r=O(\log\log N)$, the result follows.

## Verification

From this directory, with Lean 4.33.1, the pinned mathlib and Python 3.9 or later, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_digits.py
```

[The Lean proof](A072921.lean) starts with the actual decimal digit list. `DigitAcceleration.initial` and `recurrence` give the one-based source rule. `middle` proves the uniform place estimate, `velocity` bounds the partial digit sums, `estimate` gives the explicit error and `cloitre` proves the limit. The only approximation theorem used is mathlib’s proved `Real.exists_int_int_abs_mul_sub_le`. The script prints axioms and replays the compiled proof with the kernel.

[The Python check](check_digits.py) sums the entire prior history to reconstruct [Heinz’s 1,000 terms](https://oeis.org/A072921/b072921.txt) and verifies the table digest. A second implementation uses the second difference and arithmetic digit extraction through one million terms. The table illustrates slow convergence. The limit is proved independently of these computations.

## Provenance and comparison

[The dated entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A072/A072921.seq) credits Eric Angelini’s 2009 SeqFan posting, N. J. A. Sloane’s entry, Farideh Firoozbakht’s equivalent recurrence, Alois P. Heinz’s table and Benoit Cloitre’s prediction. [Harald Riede (1998)](https://www.fq.math.ca/Scanned/36-1/riede.pdf) treats moments of the digit sum over consecutive integers. Here the sampling sequence itself depends on previous digits.

On December 28, 2026, a search by A072921, the initial values, cumulative digit sums, convex sequences and the asymptotic prediction found generators and general digit estimates but no earlier solution of this recurrence’s growth problem. Independent review of the result and prior work remains open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the argument, formalization and computational checks.
