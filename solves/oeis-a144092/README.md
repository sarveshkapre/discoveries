# Which entries of Barry’s Hankel triangle are odd?

Paul Barry asked in [A144092](https://oeis.org/A144092) and [A144093](https://oeis.org/A144093) on 10 September 2008 whether the parity row sums agree with Henry Bottomley’s [A061338](https://oeis.org/A061338) at the next index. **Yes.** The two entries describe the same question.

Number rows and columns from zero. Put $N=n+1$, $e=k+1$, $d=N-e$, and let $q$ be the least power of two **strictly greater** than $e$. Then

$$
T(n,k)\text{ is odd}\quad\Longleftrightarrow\quad q\mid d\ \text{ or }\ q\mid N.
$$

For example, row $11$ has $N=12$. Its odd columns are $0,1,2,3,11$. The first three use $q\mid N$, the fourth uses $8\mid d$, and the last has $d=0$.

## From the signed transform to forward shifts

Write $c_m=\binom m{\lfloor m/2\rfloor}$ for $m\ge0$, and $c_m=0$ for $m<0$. The exact entry is

$$
T(n,k)=(-1)^{\binom{k+1}{2}}\det(c_{i+j-k})_{0\le i,j<N}.
$$

Work in $\mathbb F_2$. The sign drops out. For $m\ge0$ let $r_m=c_m\bmod2$. Then $r_0=1$, $r_{2m}=0$ for $m>0$ by the even central binomial coefficient, and $r_{2m+1}=r_m$ by Lucas’s theorem. This is the Rueppel sequence, supported at one less than powers of two. Pairing the terms equidistant from the center gives

$$
\sum_{t=0}^m r_t r_{m-t}=r_{m+1}.
$$

Multiply on the right by the unit upper triangular matrix whose entry above the diagonal at distance $h$ is $r_{h-1}$. In row $i<e$ the first nonzero entry is at $k-i$. The convolution cancels everything after it. These rows form a reversal matrix followed by zeros.

In row $e+a$ the new entry in column $j$ is

$$
r_{a+j+1}+\sum_{t<j}r_{a+1+t}r_{j-1-t}
=\sum_{t=0}^a r_t r_{a+j-t}.
$$

Thus in columns $j=e+l$ the bottom block is the unit lower triangular matrix $(r_{a-t})_{t\le a}$ times $(r_{e+t+l})_{0\le t,l<d}$. Taking determinants leaves

$$
D(d,e)=\det(r_{e+i+j})_{0\le i,j<d},\qquad D(0,e)=1.
$$

## Binary support

Reorder rows and columns by parity. For $b>0$ the two diagonal blocks at shift $2b$ vanish. If the sizes differ there is no nonzero permutation term. Otherwise the two off-diagonal blocks coincide. At shift $2b+1$ the off-diagonal blocks vanish. Consequently

$$
\begin{aligned}
D(2a,2b)&=D(a,b)^2,\qquad D(2a+1,2b)=0 \quad(b>0),\\
D(d,2b+1)&=D(\lceil d/2\rceil,b)D(\lfloor d/2\rfloor,b+1).
\end{aligned}
$$

For shift zero the extra corner $r_0$ contributes the cofactor $D(d-1,2)$ when $d>0$. The same block rules with that corner removed give $D(2a,0)=D(a,0)^2$ for $a>0$ and $D(2a+1,0)=D(a,1)^2$. Together with the odd-shift rule these give $D(d,0)=D(d,1)=1$ by induction, beginning with sizes zero and one.

Let $P(d,e)$ mean that every $2^s\le e$ has $2^{s+1}$ dividing $d$ or $d+e$. The largest test implies all the others. This is the stated $q$ rule, vacuous at $e=0$.

For positive even shifts the first test forces even size and the remaining tests halve. At odd shift $2b+1$, the product rule tests both smaller blocks. For every $2^s\le b$ their endpoints are

| Size | First block | Second block |
| --- | --- | --- |
| $2a$ | $a,a+b$ | $a,a+b+1$ |
| $2a+1$ | $a+1,a+b+1$ | $a,a+b+1$ |

The distinct endpoints differ by one, so both tests succeed exactly when the shared endpoint is divisible by $2^{s+1}$. This is the original test one level up. The extra test when $b+1=2^s$ is automatic. The shared endpoint is then a multiple of $2^s$ by the preceding test (trivially for $s=0$), and one of the two endpoints $a,a+2^s$ is a multiple of $2^{s+1}$. Induction proves $D(d,e)\ne0$ exactly on $P(d,e)$.

## Counting the support

Write $R(N)$ for the number of successful sizes $0\le d<N$. If $N=p$ is a power of two, $d=0$ works and all other shifts are smaller than $p$, so $R(p)=p$.

For $N=p+t$ with $0<t<p$, the size $d=0$ still works. For $0<d<p$ take the largest power of two at most $\max(p-d,t)$. It is at most $e=N-d$. Its double divides $p$ and exceeds both positive distances $p-d,t$, so it divides neither $d$ nor $N$. Finally for $d=p+a$ the shift is $t-a<p$. All tests are unchanged by removing $p$ from both endpoints. Hence

$$
R(p+t)=1+R(t).
$$

These are exactly the binary rules of A061338, using the corrected 21 October 2026 formula. Equivalently $R(N)=2^{v_2(N)}+\operatorname{popcount}(N)-1$ for $N>0$.

## Verification and scope

In this directory, with the pinned Lean toolchain and Python 3.10 or later, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_parity.py
```

[The Lean file](A144092.lean) proves `HankelParity.row_sum` from the signed integer matrix and the A061338 recurrence, including the elimination (`backward`), full support (`support`), and row recurrences. The replay checks the kernel declarations and prints the axiom dependencies. The Python check independently performs binary elimination on all 12,880 original matrices through $n=159$. The popcount formula reproduces the SHA-256 of [Zak Seidov’s A061338 table](https://oeis.org/A061338/b061338.txt) over indices 0 through 10000.

Sources checked 28 December 2026 include the archived [question](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A144/A144092.seq), [parity array](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A144/A144093.seq) and [comparison sequence](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A061/A061338.seq). Johann Cigler’s [Hankel work](https://arxiv.org/abs/1803.05164) treats related power-of-two supports and [backward shifts](https://arxiv.org/abs/2306.07733) of Catalan sequences. Neither the Rueppel recurrence nor the low shifts are claimed as new. Searches by both triangle IDs, A061338, parity, shifted Hankel and Rueppel determinants found no prior resolution of Barry’s row-sum question. This does not establish historical priority.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks. Independent review pending.
