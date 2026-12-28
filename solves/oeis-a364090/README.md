# The golden ratio in Martins’s additive blocks

In [OEIS A364090](https://oeis.org/A364090), Wagner Martins (9 July 2023)
asked about convergence of the logarithmic exponent and estimated it at 1.625.
For the sequence starting at index one,

$$
\lim_{n\to\infty}\frac{\log a(n)}{\log n}=\varphi=\frac{1+\sqrt5}{2}.
$$

This proves $a(n)=n^{\varphi+o(1)}$. The question of a limit for
$a(n)/n^\varphi$ is stronger and is left open here.

## Counting a partly filled block

The two seeds are 1 and 1. For each $i$ in order, add $a(i)$ to the
last term exactly $a(i)$ times. The first two blocks each have length one.
Write $S_b=\sum_{i=1}^b a(i)$. At $n>2$, let $j$ be the least index with
$S_j\ge n-2$. The numbers of steps used in blocks $1,\ldots,j$ are
$u_i=\min(a(i),\max(0,n-2-S_{i-1}))$. Thus

$$
\sum u_i=n-2,\qquad a(n)=1+\sum u_i a(i).
$$

Cauchy gives $(n-2)^2\le j\sum u_i^2\le j a(n)$, even on the first step of
a long block. Since $n\le3(n-2)$ and the sequence is nondecreasing,

$$
n^2\le9j a(n),\qquad a(n)\le n a(j). \tag{1}
$$

For $j\ge2$, put $k=\lfloor j/2\rfloor$. At least $j/2$ of the completed
blocks have length at least $a(k)$. Hence $j a(k)\le2n$ and $j\le3k$.

## Why the exponent is forced

Prove $\log a(n)\ge\varphi\log n-32$ by strong induction. The seeds
satisfy this. Because $k\le j\le n-2$, the preceding estimate and the
induction hypothesis imply

$$
(1+\varphi)\log j \le \log n+32+\log2+\varphi\log3\le \log n+37. \tag{2}
$$

For $j=1$ this holds directly. Multiply (2) by
$2-\varphi=1/(1+\varphi)$ and substitute in the first inequality of (1).
The error $\log9+37(2-\varphi)$ is less than 32. This closes the induction.

Now fix $\varepsilon>0$. Prove $\log a(n)\le(\varphi+\varepsilon)\log n+C$
by strong induction, with $C$ covering the finite initial segment where
$\log n < 74/\varepsilon+37$ and the two seeds. Equation (2) gives both

$$
\varphi\log j\le(\varphi-1)(\log n+37),\qquad
2\log j\le\log n+37.
$$

Above the cutoff, $\varepsilon(\log n-\log j)\ge37$. This absorbs the
error $37(\varphi-1)$ when substituting the induction bound at $j$ into
$\log a(n)\le\log n+\log a(j)$. Divide both bounds by $\log n$ and let
$\varepsilon$ decrease to zero.

## Evidence and scope

[The source record](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A364/A364090.seq) includes the
iteration rule and examples. [Radcliffe’s program](https://github.com/Radcliffe/OEIS-Python/blob/23e194a12e9a7e8416341661e81d441c09dc0b55/src/oeispy/A364/A364090.py)
reproduces the OEIS generator. The classical [Golomb sequence](https://oeis.org/A001462)
assigns each successive integer a multiplicity. Here the terms themselves
specify both multiplicities and increments. Searches on 28 December 2026
by identifier, initial terms, block rule and growth question found no earlier
proof for Martins’s construction. Historical priority remains unconfirmed.

In [A364090.lean](A364090.lean), `AddBlocks.seeds` and `AddBlocks.block`
verify the construction directly, including the last position of each block.
`AddBlocks.lower` and `AddBlocks.upper` give the two estimates.
`AddBlocks.exponent` is the unconditional limit.

Run in this directory with the pinned Lean toolchain and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_blocks.py
```

Lean replay uses only `propext`, `Classical.choice` and `Quot.sound`.
The Python check compares a literal generator to the sum of completed squares
plus the unfinished gain through 250,000 positions. It also compares the digest
of the [57 tabulated values](https://oeis.org/A364090/b364090.txt).
These finite checks test indexing and inequalities. The limit is proved in Lean.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof,
formalization and checks. Independent review pending.
