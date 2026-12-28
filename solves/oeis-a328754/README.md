# Why two decimal walks have exactly five slopes

Rémy Sigrist proposed the limit sets in [A328754](https://oeis.org/A328754)
and [A328753](https://oeis.org/A328753) on 27 October 2019.
Write $a_d$ for the lexicographically first sequence of distinct positive integers
in which the first nonzero digit of $a_d(n+1)/a_d(n)$ is $d$. Indices start at one.
Here are **all** subsequential limits of $a_d(n)/n$, in order within each eventual block.

| Entry | Digit | Block starts at index | Limit for each successive position |
| --- | --- | --- | --- |
| [A328754 snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A328/A328754.seq) | 3 | $172+2i$ | $2/3,\ 2$ |
| [A328753 snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A328/A328753.seq) | 2 | $47+3i$ | $7/12,\ 7/6,\ 7/3$ |

Both rows follow from a single argument. No claim is made about the seven other digits.

## Why the walk falls into blocks

Start with 1. At each step choose the least unused $y$ with $d\le 10^k y/x<d+1$
for some integer $k$, where $x$ is the preceding term.
This really gives the lexicographically first infinite walk. Every finite choice
can be continued, since $dx$ times an arbitrarily large power of ten is available.

Consider a point where the next term $m\ge11$ is the smallest unused integer
and every earlier value above $m$ is $d$ times an earlier value.
The file checks this invariant at $m=113$ for digit 3 and $m=25$ for digit 2.
The finite certificates test each specified move and every smaller positive
candidate. All tested values are at most 500, so exponents of absolute value
at least 4 cannot work.

* For digit 3 the next block is $(m,3m)$.
* For digit 2 it is $(m,2m,4m)$.

Indeed, an earlier occurrence of $dm$ would force an earlier occurrence of $m$.
The same argument twice rules out $4m$ for digit 2. At each multiplication
step from $x$ we have $(d+1)x\le10m$, so the smaller decimal bands lie
strictly below $m$. This forces the indicated multiplications.

Afterwards both $m+1$ and $m+2$ are in the band with $k=1$.
For instance, with $x=3m$ we have $9m \le 10(m+1)<10(m+2)<12m$.
The same upper inequality works for $x=4m$, with lower bound $8m$.
Every used value above $m$ is still $d$ times a used value, so at least one of
these consecutive candidates is free. The least free one restores the invariant.

## Counting the starts

Put $w=2$ for digit 3 and $w=3$ for digit 2. Write $m_i$ for the start of
block $i$, numbered from zero. Let $B_i(t)$ count starts at most $t$ among
the first $i$ completed blocks. Write $S(t)$ for the number of terms at most
$t$ in the initial segment before block zero. For integer $0\le t<m_i$ we have

$$
t=S(t)+\sum_{j=0}^{w-1} B_i(\lfloor t/d^j\rfloor).
$$

All smaller positive integers have appeared exactly once. Subtract the
identity at $\lfloor t/d\rfloor$ to leave just two boundary terms.

$$
B_i(t)-B_i(\lfloor t/d^w\rfloor)
=t-\lfloor t/d\rfloor-S(t)+S(\lfloor t/d\rfloor).
$$

Set $\rho=(1-1/d)/(1-1/d^w)$ and $E_i(t)=B_i(t)-\rho t$.
The two rounding errors and the initial segment give

$$
|E_i(t)|\le |E_i(\lfloor t/d^w\rfloor)|+C,
\qquad C=2+\text{length of the initial segment}.
$$

A convenient bound is $|E_i(t)|\le2C\sqrt t$. Induct from zero, using
$2\sqrt{\lfloor t/d^w\rfloor}\le\sqrt t$ and $1\le\sqrt t$ for $t>0$.
At $t=m_i-1$ the count is exactly $i$. Since the starts strictly increase,
$i/(m_i-1)\to\rho$.

With $b$ the first index in the table, position $j$ in block $i$ thus gives

$$
\frac{a_d(b+wi+j)}{b+wi+j}=\frac{d^j m_i}{b+wi+j}
\longrightarrow \frac{d^j}{w\rho}.
$$

Every infinite subsequence revisits at least one position infinitely often.
Uniqueness of limits rules out any further accumulation point.

## Reproduction and credit

Run in this directory with the pinned Lean toolchain and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_walks.py
```

[The Lean proof](A328754.lean) uses exact integer inequalities for both
signs of the decimal exponent. In `LeadingDigit` the statements `greedy`,
`start2` and `start3` establish the construction and initial conditions,
`block` handles the infinite tail, and `digit_three` and `digit_two` give
both directions of the limit classifications. The replay prints axioms
and runs `leanchecker`. It does not depend on the Python program.

The independent integer implementation checks the first 1,000 terms of each
walk against digests of Sigrist's [digit 3](https://oeis.org/A328754/b328754.txt)
and [digit 2](https://oeis.org/A328753/b328753.txt) tables. It also tests the
block construction and discrepancy estimate for 100,000 blocks per digit.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof,
formalization and checks. Sigrist supplied the definitions, data and predicted
fractions. No earlier proof was located in the searches of 28 December 2026.
Independent review is pending.
