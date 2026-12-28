# The row ratios of Hanna’s matrix escape every fixed bound

Paul D. Hanna asked on 12 April 2005 whether the row sums of
[A105535](https://oeis.org/A105535) have successive ratios approaching a
number near two. The row sums form [A105536](https://oeis.org/A105536).
The last ratio in the published prefix is about $2.000572631$.
In fact, with rows indexed from zero,

$$
\lim_{n\to\infty}\frac{S_{n+1}}{S_n}=+\infty.
$$

Two effects matter. Diagonal entries create columns of arbitrarily fast
geometric growth. That alone would only exclude a finite limit. A bound
on the shortfall in each row rules out dips back to a bounded ratio.

## Reading the matrix

Put $q(r)=r(r+1)/2$. For $j=q(r)+s$ with $0\le s\le r$, the rule is

$$
A_{n,j}=(A^{n-j+1})_{r,s}\qquad(0\le j\le n).
$$

Indeed $j$ is the position on the diagonal of offset $n-j$, and also
the position in the flattened power. The matrix is lower triangular,
with $A_{0,0}=1$ as in the [dated source](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A105/A105535.seq).
Write $S_n=\sum_{j=0}^n A_{n,j}$.

The first column consists of ones. Then $A_{1,1}=A_{1,0}=1$, so in the
leading two-by-two block $(A^m)_{1,0}=m$. Hence $A_{n,1}=n$ for $n\ge1$.
For $j\ge2$ we have $r<j$, so all other entries are determined by
earlier rows. This constructs the unique matrix.

## How a constant becomes a geometric column

Take any integer $i\ge1$, put $m=q(i)+1$ and $j=q(m)+m$. Then

$$
A_{m,m}=A_{i,1}=i,\qquad A_{n,j}=i^{n-j+1}\quad(n\ge j).
$$

For every positive integer $B$, take $i=B^2$. For $n\ge 2j$ this gives
$S_n\ge B^{n+1}$. As an early example, $i=2$ produces column 14.
Column 35 already has base three.

## A uniform bound on the cost of strict steps

The following bounds hold together by induction on $n$,

$$
A_{n,j}\le 2^{n^2},\qquad A_{n,j}\le 2^{2j(n-j+1)}.
$$

The first two columns satisfy both directly. For $j\ge2$, all entries
in the block through row $r$ are at most $2^{r^2}$ by induction. Each
matrix multiplication sums at most $r+1\le 2^r$ terms. An entry of the
$m$-th power is therefore at most $2^{(r^2+r)m}$. Use $r^2+r\le 2j$ and
$n^2-2j(n-j+1)=(n-j)^2+j(j-2)\ge0$.

Set $w_r=2^{2r^2+r}$. For $t<r$ the second bound gives
$A_{r,t}w_t\le 2^{2r^2}2^t$, since $t(r-t+1)+t^2\le r^2$.
Summing a geometric progression gives

$$
\sum_{t<r} A_{r,t} w_t\le w_r.
$$

## Controlling a single ratio

For every integer $L\ge1$ and $p\ge0$ we claim

$$
L(A^p)_{r,s}\le (A^{p+1})_{r,s}+L(L+1)^p w_r.
$$

For $p=0$ use $w_r\ge1$. If $A_{r,r}\ge L$, the diagonal term alone
suffices. Otherwise multiply the preceding inequality at exponent $p-1$
and row $t$ by $A_{r,t}$ and sum over $t\le r$. The weighted error costs
at most $(L+1)w_r$ in place of $w_t$ by the strict-step bound and the
diagonal bound. This closes the induction.

Apply this to each position $j\le n$. Here $p=n-j+1$ and
$2r^2+r\le 4n$. Summing, and allowing the extra entry of the new row,

$$
L S_n\le S_{n+1}+(n+1)L(L+1)^{n+1}2^{4n}
\le S_{n+1}+\big(32(L+1)^2\big)^{n+1}.
$$

By the geometric-column argument the final error is at most $S_n$ for
all sufficiently large $n$. Thus the ratios are eventually at least
$L-1$ for every $L$.

## Reproduce and compare

Run in this directory with Elan and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_rows.py
```

[Lean](A105535.lean) constructs the matrix, proves uniqueness and checks
the full real limit in `PowerTriangle.ratio`. The runner audits axioms
and replays the module with `leanchecker` under Lean 4.33.1.

[Python](check_rows.py) stabilizes a finite block by simultaneous
replacement, then multiplies on the right. It matches the 90 entries of
A105535, the 35 [row sums](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A105/A105536.seq), and the prefixes for the
[square](https://oeis.org/A105537), [its sums](https://oeis.org/A105538)
and the [cube](https://oeis.org/A105539). The printed ratios are
illustrations. The proof uses no floating-point estimates.

The question in A105535 and A105536 is one claim. The column rule in
[A105540](https://oeis.org/A105540) defines a different matrix. A search
on 28 December 2026 by the two identifiers, author, flattened powers,
row-ratio wording and numerical tail found no previous resolution.
Independent review is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
proof, formalization and checks.
