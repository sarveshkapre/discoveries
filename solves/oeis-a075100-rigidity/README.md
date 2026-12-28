# Every optimal construction splits its outputs in half

For example, making all 256 eight-bit words as cheaply as possible forces exactly 20 intermediates. All sixteen four-bit words and all four two-bit words must appear. No other intermediate can appear.

This strengthens the [doubling formula](../oeis-a075100/README.md) for Colin Mallows’s [A075099](https://oeis.org/A075099) and [A075100](https://oeis.org/A075100). The two packages describe a single result in the catalog.

## The statement

Let $C(n)$ be the minimum number of distinct intermediate words needed to generate all binary words of length $n$ by concatenation. Letters are free. Products may be reused. In any minimum pool for length $2n$, with $n\ge2$,

* every word of length $n$ occurs,
* no word longer than $n$ occurs as an intermediate, and
* the shorter words form a minimum pool for length $n$.

Thus every possible final cut in the pool is balanced. Different schedules can realize the same pool. When the target length is a power of two, iteration forces the entire pool.

## Why an unbalanced construction cannot tie

Use $N=2^n$, $c=C(n)$ and let $s,r,\ell$ count intermediate words below, at and above length $n$. For $n\ge3$ there is at least one short word, since a first product has length two. A given long word can pair only with short words of one fixed length. The number of possible partners is at most

$$
K=\begin{cases}
\max(2,s)&s\le4,\\
\max(4,s-2)&s\ge5.
\end{cases}
$$

The sharper bound comes from the cost of building the partners. If there are five or more words at one length $j$, then $j\ge3$. Suppose the only shorter nonletter is the first two-letter word $t$. Words of length three can then only be $0t,1t,t0,t1$. At length four only $tt$ is possible, and nothing longer can be formed in one cut. Thus at least two shorter intermediates are needed.

If $m=N-r\ge1$, counting possible final cuts and assuming total intermediate cost at most $c+N$ gives

$$
m(2N-m)\le 2K\ell\le 2K(c+m-s).
$$

The left side minus the last expression is concave in $m$. Check the endpoints using the [construction estimates](../oeis-a075100/README.md) $4c\le N+8$, $4c\le 2N-4$ and $(c-1)^2+2<4N$. The second follows from the first for $N\ge16$ and from $C(3)\le3$ at $N=8$.

At $m=1,N$, the respective upper bounds on the right side are as follows.

| Case | At $1$ | At $N$ |
|---|---|---|
| $K=2$ | $4c$ | $4(c+N-1)$ |
| $K=3$ | $6(c-2)$ | $6(c+N-3)$ |
| $K=4$ | $8(c-3)$ | $8(c+N-4)$ |
| $K\ge5$ | $(c-1)^2/2$ | $(c+N-1)^2/2$ |

The final row uses $s\ge K+2$ and completion of the square. Each column is strictly below $2N-1$ or $N^2$, respectively. In particular $c+N-1\le 11N/8$. This rules out every missing word even in a tie. The full layer leaves exactly $c$ places for its own construction, hence no room for long words.

At $n=2$, a two-letter word is needed. With $1\le r<4$ and $r+\ell\le4$, the output count is at most $r^2+4(4-r)<16$.

## Verification

Keep the two sibling directories together. From this directory run

```sh
(cd ../oeis-a075100 && lake exe cache get)
sh reproduce.sh
```

The [script](reproduce.sh) first rebuilds and replays the original proof. [Rigidity.lean](Rigidity.lean) imports that module. Within `BinaryProgram.Rigidity`, `optimal_structure` proves the three pool assertions and `balanced_outputs` treats every legal final cut. Both replay in Lean 4.33.1 with only `propext`, `Classical.choice` and `Quot.sound`. The [Python checks](check_rigidity.py) enumerate all feasible pools at length four and test the strict inequality for 774,772 parameter choices with $3\le n\le10$.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed this research. OpenAI Codex developed the strengthened bound, wrote the proofs and code, and ran the checks. The original [finite computations](https://github.com/Siddhartha-Mahajan/oeis-sequences-audit/blob/0da016565a2069af594324c2b3a91fe436605c6d/entries/exact_terms/A075099/MANUSCRIPT.md) address costs at particular lengths. Historical priority and independent review remain open.
