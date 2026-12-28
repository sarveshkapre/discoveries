# A082396 grows strictly slower than a quadratic

**The limit is zero.** In [A082396](https://oeis.org/A082396) Benoit Cloitre asks whether $a(k)/k^2\to 1/2$. Paolo Xausa suggested zero from numerical evidence on January 30, 2025. The following construction proves Xausa's prediction. At every integer scale $b\ge 4000$ there are at least $2^{7b}$ hits below $2^{13b}$.

Cloitre introduced [the word](https://oeis.org/A082850), [its partial sums](https://oeis.org/A082851) and the divisibility question on April 14, 2003. Write $W_0$ for the empty word and $W_{j+1}=W_j W_j [j+1]$. The words are nested prefixes. Let $T(n)$ be the sum of the first $n$ letters and $D(n)=2n-T(n)$. A hit is a positive $n$ with $D(n)>0$ and $D(n)\mid n$. The sequence $a$ lists hits in increasing order, starting with $a(1)=1$. The positivity test excludes division by zero.

## How to control a deficit

A whole $W_j$ has length $2^j-1$ and deficit $j$, by induction. Cutting at the join between two copies gives

$$D(2^j-1+r)=j+D(r)\qquad(0\le r<2^j).$$

In particular $0\le D(n)\le m^2$ for $n<2^m$. Induct on $m$, using the whole word when $n=2^m-1$ and the cut for prefixes extending into the second copy.

Let $S$ be a finite set of bit positions, all at least $a$, and write $V(S)=\sum_{i\in S}2^i$ and $w(S)=\sum_{i\in S}i$. For $x\ge0$ with $x+|S|<2^a$,

$$D(V(S)+x)=w(S)+D(x+|S|).$$

Indeed, removing the largest bit $2^j$ by the cut adds one to the residual argument. The lower bits sum to at most $2^j-2^a$, so the cut remains valid at every step. Thus we can choose bits almost freely and pay a correction depending only on their number.

## Make the divisor a power of two

Fix $b\ge4000$. Take the first power of two $P$ strictly above $24b^2$, so $P\le48b^2$. We want many distinct integers whose deficit is exactly $P$ and whose low bits all vanish.

1. Partition $[b,13b)$ into $b$ blocks of twelve positions starting at $s_i=b+12i$. For a parameter $t$, choose eight positions in each of the first $t$ blocks and three in every other block. The sum $B_t$ of block starts with those multiplicities ranges from $21b^2-18b$ to $56b^2-48b$, increasing by $5s_t\le65b$ per step. For the largest $t$ with $B_t+210b\le P$ we therefore have $210b\le P-B_t\le275b$.
2. Every resulting high set $S$ has $B_t\le w(S)\le B_t+88b$. Reserve exactly 400 further bits. With $K=|S|+400$ we have $D(K)\le 2K\le18b$. Thus the remaining sum $R=P-w(S)-D(K)$ lies in $[104b,275b]$.
3. Write $R-79800=400u+v$ with $0\le v<400$. Take $u,u+1,\ldots,u+400$ and omit $u+400-v$. The surviving set $L$ has 400 positions and sum $400u+79800+v=R$. The bounds on $R$ put every position in $[\lfloor b/8\rfloor,b)$.
4. Both $P$ and $K$ are below $2^{\lfloor b/8\rfloor}$ since $48b^2$ is already below that quantity. The digit identity with $x=0$ gives $D(V(S\cup L))=P$. Every chosen bit is divisible by $P$, as required.

The high bits recover $S$. There are at least 128 choices per block since $\binom{12}{8}=495$ and $\binom{12}{3}=220$. All hits are below $2^{13b}$, proving the bound.

## Pass to all indices

If $128^b\le k<128^{b+1}$, the count at scale $b+1$ gives $a(k)<2^{13(b+1)}$. For $k\ge128^{4000+j}$ this implies $2^j a(k)<k^2$. This proves infinitude and the zero limit without interpolation assumptions on the gaps. The constants are conservative. The proof gives no asymptotic equivalent for $a(k)$.

The related question in A082851 also has an affirmative answer. Its expression $(2-T(n)/n)\sqrt n\log n$ equals $D(n)\log n/\sqrt n$ for $n>0$. On $2^m\le n<2^{m+1}$ it is between zero and $(m+1)^3\log(2)/(\sqrt2)^m$, so it even tends to zero.

## Verification and credit

Run in this directory with the pinned Lean toolchain and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_deficits.py
```

[Lean](A082396.lean) starts from the concatenated lists. In namespace `RulerSums` see `binary`, `abundance`, `infinite`, `hit_term`, `rate`, `zero_limit` and `discrepancy`. The replay checks the module with `leanchecker` and prints axioms. It uses only `propext`, `Classical.choice` and `Quot.sound`.

The Python check regenerates the word through depth 20, reproduces the second-column digests of Xausa's [10,000 hits](https://oeis.org/A082396/b082396.txt) and [16,383 sums](https://oeis.org/A082851/b082851.txt), then checks nine constructed hits by removing whole words. The program is an independent arithmetic check, outside the proof.

The [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A082/A082396.seq) records both predictions. Franklin T. Adams-Watters recorded the single-letter copy rule in A082850 in 2006. The construction here counts distinct divisible prefixes. Searches by the three identifiers, author names, partial sums, divisibility and the limit found no earlier proof of the count or limit. Historical priority and independent review remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
