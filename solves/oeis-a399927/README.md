# The frequency of 1 in A399927 does not converge

[Hendrik Untch’s A399927](https://oeis.org/A399927), introduced 16 September 2026, is the lexicographically least sequence in which each entry equals the distance to the nearest strictly larger entry. The observed frequency of 1 is close to 0.6. **There is no limiting frequency.** More precisely,

$$
\liminf_{n\to\infty}\frac{\#\{i\le n:a_i=1\}}{n}\le0.6013
<0.6018\le
\limsup_{n\to\infty}\frac{\#\{i\le n:a_i=1\}}{n}.
$$

These are bounds, without a claim that either is sharp. The oscillation can be proved using only the counts at record positions.

## Which word is being counted?

Write $T_j=j(j+1)/2$. Let $G(n)$ denote a word of length $n-1$ between two endpoints at distance $n$. Start with the empty word, `1`, `11`, `121` at distances 1 through 4. For $n\ge5$ write uniquely

$$
n=T_k+2+z,\quad 0\le z\le k,\qquad L=T_{k-1}+2,\quad R=k+z.
$$

Then $L+R=n$. Untch’s recursion is

$$
G(n)=G(L)\ [\min(L,R)]\ G(R).
$$

Brackets denote one letter. Start the sequence at 1 and, after each record $j$, append $G(j)$ and the next record $j+1$. The record $Y+1$ is at $1+T_Y$. This uses integer triangular cutoffs throughout.

### Why the recursion gives the lexicographic minimum

For an interior position the endpoints suffice whenever each is larger than the interior values. We prove the following stronger comparison for use on shorter intervals. The displayed gap is valid with endpoints above its maximum. It is lexicographically least even among competing valid gaps whose right endpoint exceeds their interiors and whose left endpoint exceeds the **displayed** gap’s maximum. Outside the interval, entries past an endpoint cannot give an earlier witness to a value smaller than that endpoint.

Here is the induction in detail. For $n\le4$ the assertion is immediate from the distance test. In particular at distance 4 a beginning `11` would force the third position to exceed 1, impossible beside the higher right endpoint. For $n\ge5$ put $p_t=2+T_{t-1}$. Expanding the left subwords shows that the word starts with two ones. At $p_t$ for $2\le t<k$ it has $t$, followed by $G(t)$, and at $p_k=L$ it has $H=\min(L,R)$ followed by $G(R)$. Indeed $p_2=3$ and $G(p_{t+1})=G(p_t)[t]G(t)$ for $t\ge2$.

The maximum of a valid higher-ended gap of distance $s$ is at most $\lfloor s/2\rfloor$, by the two distances to the endpoints. Thus in the proposed word each gap $G(t)$ has maximum below $t$, and $G(R)$ has maximum below $H$ since $R\le2k$ and $L>k$. The displayed maximum is $H$. The initial ones, the intervening records at distances $t$ from their successors, and the final pivot at distance $H$ from a nearer endpoint all have the required witnesses. The smaller gaps are valid by induction.

A lexicographically smaller candidate must also start with two ones. The second then forces position 3 to exceed 1. At each subsequent forced position $p_t$ the value is at least $t$. Equality for $t<k$ forces a larger value exactly $t$ places to the right, since the previous interior is smaller and $p_t>t$. Between these two positions all values are below $t$. A larger one is too close to the first position and an equal one is too close to the next higher position. Induction therefore minimizes that intervening gap by $G(t)$.

At $p_k$ a value $v$ with $k\le v<H$ would force a larger value $y$ exactly $v$ places to its right, still in the interior. But the higher right endpoint is then only $R-v\le v<y$ away. This rules out a smaller pivot. After matching $H$, the induction hypothesis on the last $R$ positions applies even if the competing suffix contains a tie with $H$. This proves the stronger comparison.

Finally the least initial value is 1. In any continuation after a record $j$ the next larger value must occur exactly $j$ places later, and the intervening values are strictly below $j$ by the same distance argument. The gap is minimized by $G(j)$ before we choose the next record. The smallest possible next record is $j+1$, and this choice allows the displayed construction to continue indefinitely.

## Gap counts and finite bounds

Let $F(n)$ count ones in $G(n)$, with $F(0)=0$, and set $P(k)=2+\sum_{i<k}F(i)$. Expanding the left subwords gives $F(L)=P(k)$ for $k\ge2$. The pivot contributes no ones, so

$$
F(T_k+2+z)=P(k)+F(k+z).
$$

Write $B(X)=T_X+1$. For two different error functions the following starting estimates hold simultaneously.

| $d(n)$ | $K$ | $X=B(K)$ | bound for every $n\le X$ |
| --- | ---: | ---: | ---: |
| $6020n-10000F(n)$ | 90000 | 4050045001 | $4d(n)\le X$ |
| $10000F(n)-6010n$ | 800000 | 320000400001 | $4d(n)\le X$ |

These finite checks do not iterate to $X$. The gap recursion and $0\le F(r)\le r$ give respective upper bounds $6020(L+2k)-10000P(k)$ and $10000P(k)+3990(2k)-6010L$ for $k\le K$. The Python check scans these $k$ directly. Their maxima are 512465320 and 53443725630.

Lean independently groups the indices $k=u+z$ where $u=T_j+2$ and $0\le z\le j$. For instance $P(k)$ lies between $P(u)+zP(j)$ and $P(u)+z(P(j)+2j)$. Also $L(k)-L(u)$ lies between $zu$ and $z(u+j)$, writing $L(k)=T_{k-1}+2$. Linear interpolation thus reduces the checks to the two ends of each block. The block totals use the exact recurrence

$$
P(T_{j+1}+2)=P(T_j+2)+jP(j)+P(2j+1).
$$

Lean generates a packed table for the small arguments and verifies its initial values and recursion in the kernel.

## Why the oscillation persists

For either error function call $(q,X)$ admissible if $q\ge1$, $X\ge10^6q$ and

$$
4q d(n)\le(8q-8)n+X\qquad(0\le n\le X).
$$

The table supplies the two starts with $q=1$. We claim that $(2q,B(X))$ is again admissible. For $5\le n\le B(X)$ the associated $k$ is at most $X$ and the gap recursion gives

$$
d(n)\le\sum_{i<k}d(i)+20000(k+1).
$$

Indeed the two omitted terms are the contribution from two initial units and the error at $k+z\le2k$. Summing the old bounds and doubling leaves the inequality

$$
2kX+160000q(k+1)\le8T_k+B(X).
$$

This holds because $k\ge2$, $X\ge10^6q$ and $4k^2+X^2/2\ge(5/2)kX$, the last inequality following by adding the squares of $X-2k$ and $X-3k$ and $3k^2$. Here $n\ge T_k$ absorbs the extra slope. The first five indices use the previous bound and $B(X)\ge2X$.

This gives arbitrarily large admissible scales for each orientation. Summing the admissible bound through $X$ gives $\sum_{i\le X}d(i)\le2T_X$. At the record position $B(X)$ there are exactly $1+\sum_{i\le X}F(i)$ ones. Substitution gives the two separated ratios at the top of the page, including the initial 1.

## Reproduction and attribution

In this directory with Lean 4.33.1 and Python 3.10 or newer, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_gaps.py
```

[Isolation.no_limit](A399927.lean) proves nonconvergence for the concrete recursively generated words, including the finite bounds, propagation and record counts. The lexicographic characterization is the separate written induction above. Python also builds the least gaps independently by splitting at all possible occurrences of the maximum through distance 144. It verifies the nearest-larger rule for the first 10000 positions and matches [Untch’s reference table](https://oeis.org/A399927/b399927.txt) by SHA-256.

Sources checked 28 December 2026 include [the OEIS snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A399/A399927.seq) and [Sean Irvine’s implementation after Untch](https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a399/A399927.java). The general idea of propagating signed errors by triangular scaling also appears in [our earlier work on A094186](https://github.com/sarveshkapre/discoveries/pull/218). The gap recursion, error certificates and distance argument here are specific to Untch’s question. Searches for A399927, Untch, topographic isolation, nearest higher neighbor and limiting frequency found no prior resolution. Historical priority remains unproven.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks. Independent review pending.
