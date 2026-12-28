# The successive row-sum ratio in A105541 tends to one

In [A105540](https://oeis.org/A105540) and [A105541](https://oeis.org/A105541),
Paul D. Hanna (13 April 2005) suggested a limiting ratio near $\sqrt2$.
Writing $S_n$ for the sum of row $n$ starting at zero, we prove

$$
1\le S_{n+1}/S_n\longrightarrow 1.
$$

For instance, the ratio at $n=50$ is about $1.4453$. At $n=798$ it
is still about $1.1693$. The proof below controls every sufficiently
late ratio, with an explicit but conservative threshold.

## The two initial entries

Put $q(r)=r(r+1)/2$. The [column rule](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A105/A105540.seq)
for the lower triangular matrix $A$ is

$$
A_{j+d,j}=(A^{j+1})_{r,s},\qquad d=q(r)+s,\quad 0\le s\le r.
$$

The two starting entries $A_{0,0}=A_{1,0}=1$ must be read from the
published terms. Their equations are identities. All other positions
use earlier rows because $r<j+d$. This constructs the matrix uniquely.

At $d=0$ the diagonal is one. At $d=1$ the leading two-by-two block
gives $A_{j+1,j}=j+1$. These two facts control the large powers.

## Factorial bounds

Write $P_p(r,s)=(A^p)_{r,s}$. We use

$$
A_{r,t}\le r!/t!,\qquad
P_{p+1}(r,s)\le (p+r)!/p!\le (p+r)^r,\qquad
P_p(r,0)\ge p^{\underline r}.
$$

Here $p^{\underline r}$ denotes the falling factorial, zero for $p<r$.
For the first two bounds, induct on the row of $A$. On an initial block
where the entry bound holds, the power bound for $p=0$ is immediate.
Passing from $p$ to $p+1$ uses

$$
\sum_{t=0}^r\frac{r!}{t!}\frac{(p+t)!}{p!}
=\frac{(p+1+r)!}{(p+1)!}
$$

by the binomial summation identity. The power bound on earlier rows now
gives $A_{j+d,j}\le(j+r)!/j!\le(j+d)!/j!$ because $r\le d$.
The two starting entries satisfy the bound directly.

For the lower bound keep only paths with $r$ unit descents and all
remaining steps diagonal. Each has weight $r!$, and the descent positions
can be chosen in $\binom p r$ ways.

## Why one more power has little effect

Let $D_p=P_{p+1}-P_p$. Its entries are nonnegative since the diagonal
is one. Marking a strict step gives

$$
(p+1)D_p(r,s)\le rP_{p+1}(r,s).
$$

Indeed, with $N=A-I$, marking any specified step gives the same matrix
$NA^p$ since $N$ commutes with $A$. Each path descends strictly at most
$r$ times. Lean proves this inequality by induction using the strict
first-step sum.

Align consecutive rows at distance $d$ from the diagonal. An existing
term changes from $P_p(r,s)$ to $P_{p+1}(r,s)$ with $p=n-d+1$.
Fix an integer $L\ge1$ and put $k=\lfloor r_*/4\rfloor$, where
$q(r_*)\le n+1<q(r_*+1)$. Once $k\ge4$ we have

$$
8k^2\le n,\qquad n+2\le32k^2,\qquad r\le5k
$$

for all positions considered. If $p>Lr$, the marked-step bound gives
$LD_p(r,s)\le P_{p+1}(r,s)$. Otherwise the upper bound gives
$P_{p+1}(r,s)\le C=(5(L+1)k)^{5k}$. The new position $d=n+1$ has
power one and satisfies this same bound. Summing gives

$$
L(S_{n+1}-S_n)\le S_{n+1}+(n+2)LC.
$$

A single term at $d=q(3k)$ contributes at least $(k^2)^{3k}$ to $S_n$.
Indeed $p+1-3k\ge k^2$ there, so each falling-factorial factor suffices.
On the other hand, $k^2\le4^k$ and $32L\le(32L)^k$ imply

$$
(n+2)LC\le\big(128L(5(L+1))^5 k^5\big)^k\le k^{6k}
$$

as soon as $k\ge128L(5(L+1))^5$. Taking $L=M+1$ gives, for each
positive integer $M$,

$$
1\le S_{n+1}/S_n\le 1+2/M
$$

whenever $n\ge q(4(4+128(M+1)(5(M+2))^5))$. This proves the limit.

## Reproduction and comparison

From this directory with Elan and Python 3, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_rows.py
```

[Lean](A105540.lean) proves existence, uniqueness, the marked-step
inequality, the threshold in `ColumnPowers.Hanna.relative` and the limit in
`ColumnPowers.ratio`. The runner checks axioms and replays the module
with the Lean 4.33.1 kernel checker.

[Python](check_rows.py) uses simultaneous finite-block iteration and
right multiplication. It checks the published prefixes of the triangle,
the [row sums](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A105/A105541.seq), the
[square](https://oeis.org/A105542), its [first column](https://oeis.org/A105543)
and [row sums](https://oeis.org/A105544), and the [cube](https://oeis.org/A105545).
The numerical ratios illustrate the slow approach.

The [companion diagonal problem](https://github.com/sarveshkapre/discoveries/pull/262)
shares the indexing routines, finite multiplication and verification
approach adapted here. Its diagonal is unbounded and the ratios diverge.
The present column rule has unit diagonal and requires the factorial
and marked-step arguments above. A105540 and A105541 are one claim.
Searches by identifier, author, matrix rule and proposed limit on
28 December 2026 located no prior resolution. Independent review pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
proof, formalization and checks.
