# Two adjacent ranks at the Catalan boundary

Write $S_n=\sum_{j=0}^n C_j$ for [A014137](https://oeis.org/A014137) and $D_n$ for [A006894](https://oeis.org/A006894), with $D_0=0$ and $D_{n+1}=1+\binom{D_n+1}{2}$. Use the zero-based ordering of [A014486](https://oeis.org/A014486). Let $R$ be the reflected arithmetic code [A071651](https://oeis.org/A071651) and $U$ the ordinary code [A071653](https://oeis.org/A071653).

**Boundary theorem.** The two entries on either side of the size cut are as follows for every $n\ge0$.

| Index | $R$ | $U$ |
|---|---|---|
| $S_n-1$ | $D_{n+1}-1$ | $D_n$ |
| $S_n$ | $D_{n+1}$ | $D_{n+2}-1$ |

This proves Antti Karttunen's 30 July 2012 observations in [A071651](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A071/A071651.seq) and [A071653](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A071/A071653.seq). For example, $S_3=9$. The reflected codes at indices 8 and 9 are 10 and 11, while the ordinary codes are 4 and 66.

## Identifying the two trees

In a plane binary tree the empty word codes the empty tree. A node with child words $u,v$ has balanced word $1u0v$. The first return of the balance to zero recovers that split. Numeric order first compares the number of internal nodes and then compares words lexicographically. There are $C_n$ words at size $n$.

The first word of size $n$ is $(10)^n$. A nonempty left subtree puts a 1 in the second position, so taking the empty left subtree at each step gives the unique minimum. The last word is $1^n0^n$, since every such word contains exactly $n$ ones. These are respectively the right and left combs. Thus the boundary in the table runs from the left comb of size $n$ to the right comb of size $n+1$.

## Evaluating the combs

Set $T(x)=x(x+1)/2$. In [Karttunen's definitions](https://oeis.org/w/index.php?title=User:Antti_Karttunen/Catalania/Alternative_Catalan_Orderings&oldid=1613262), both codes of the empty tree are zero. If $x,y$ are the corresponding codes of the left and right children, the new code is $1+T(x+y)+x$ for $R$ and $1+T(x+y)+y$ for $U$.

For $R$ the right comb iterates $x\mapsto 1+T(x)$ from zero, giving $D_n$. The left comb iterates $x\mapsto1+T(x)+x=T(x+1)$ from zero. Its value is $D_{n+1}-1$ by induction. Switching to $U$ interchanges the two combs. This gives the table.

## A sharp separation for arbitrary trees

For either code $c$ and a tree $t$ of height $h$ and size $m$, with the empty tree of height zero,

$$
D_h\le c(t)< D_{m+1}.
$$

The two combs attain the two integer extremes. In particular, every tree of size at most $n$ ranks below every tree of height at least $n+1$.

For the lower bound follow a child of maximal height and use monotonicity of $T$. For the upper bound use

$$D_{i+1}+D_{j+1}\le D_{i+j+1}+1.$$

The case $i=0$ is equality. If the inequality holds at $i$, then $T(D_{i+1})+D_{j+1}-1\le T(D_{i+j+1})$, since $T(x+d)\ge T(x)+d$. This is the next case. Now if the two child sizes are $i,j$, induction gives $x+y+1\le D_{i+j+1}$. Either node code is at most $T(x+y+1)$, hence strictly less than $D_{i+j+2}$.

## Prior observations

Paul D. Hanna recorded the lower-right table entry in A071653 on 4 January 2007 using [A072638](https://oeis.org/A072638). The maximum position for size $n$ is also stated in [A071673](https://oeis.org/A071673). These observations are credited here. The question addressed is Karttunen's remaining boundary identity and its reflected counterpart. Searches on 28 December 2026 by both permutation numbers, their inverses, the Catalan sums, A006894 and arithmetic global ranking found no earlier proof of the full boundary identity. This is a short consequence of the packing rules. Independent review is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.

## Reproduction

Run in this directory with the pinned toolchain and Python 3.8 or later.

```sh
lake exe cache get
sh reproduce.sh
python3 check_endpoints.py
```

[The Lean source](A071651.lean) defines `position` by counting preceding sizes and lexicographically smaller trees of the same size using Mathlib's Catalan enumeration. Theorems `CatalanEdges.at_first` and `at_last` identify the two positions in both directions. Theorems `karttunen`, `sharp_bounds` and `separation` prove the table and the inequalities. [The independent check](check_endpoints.py) enumerates balanced binary integers through size eight, splits at first returns, and regenerates the SHA-256 of both published tables. To compare directly, supply the directory containing [b071651.txt](https://oeis.org/A071651/b071651.txt) and [b071653.txt](https://oeis.org/A071653/b071653.txt) as its argument.
