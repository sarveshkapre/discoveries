# The stable tail of the square tiling triangle is sharp

Christopher Hunt Gribble's [A226912](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A226/A226912.seq)
(June 22, 2013) counts lists of integer square sizes tiling an $n$ by $n$
lattice board. Different arrangements of the same sizes count once.
Let $T(n,k)$ be the number of lists containing $k$ squares including
unit squares. For $n\ge7$,

$$T(n,k)=T(n-1,k+1-2n)\qquad
(\lfloor n^2/2\rfloor+3\le k\le n^2).$$

At $k=\lfloor n^2/2\rfloor+2$ the left side is **strictly larger**.
In the stable range the common entry is the coefficient of $x^{n^2-k}$
in $\prod_{s\ge2}(1-x^{s^2-1})^{-1}$.

## Reduce to a packing question

Keep the nonunit side lengths in nonincreasing order, including
multiplicities. Their **deficit** is $D=\sum_s(s^2-1)$.
Every placement on lattice coordinates can be completed by filling all
free cells with units. It then has exactly $n^2-D$ tiles. Going down one
board size preserves the side list if it still fits, removing $2n-1$
unit tiles.

We prove a stronger fact. **Every** nonunit list with $2D+4<n^2$
fits on the $(n-1)$ by $(n-1)$ board. This gives both the row identity
and the coefficient formula. The step just before the stable range is
different. Two sides $\lceil n/2\rceil,\lfloor n/2\rfloor$ sum to $n$,
so they fit side by side on the large board and cannot be separated on
either axis of the small one. Their deficit is $\lceil n^2/2\rceil-2$.
All lists from the smaller board still fit on the larger board.
The sets are finite because $D$ bounds both the length and every side.

## Pack in horizontal shelves

Use width $n-1$ and decreasing side lengths. Start a shelf with side $p$,
give it height $p$, take the longest prefix fitting across, and start
the next shelf with the first unused square. Suppose the list fails.
A side at least $n$, or two sides with sum at least $n$, already forces
$2D+4\ge n^2$, using $2(a^2+b^2)\ge(a+b)^2$.
So suppose neither occurs. The first two shelves fit vertically, and
there must be a third head, even if it will not fit. Write the first
three heads as $a\ge b\ge c\ge2$.

Consider the tiles after a head $p$ on its shelf. If the next head is
$q$, their widths sum to at least $n-p-q$, by integrality. Each such
tile has side $x\ge q$ and $x^2-1\ge(q-1/2)x$. There is at least one
such tile since $p+q<n$. Total width at least three also forces deficit
at least six, by two nonunit tiles or one tile of side at least three.
Thus the extra deficit on that shelf is at least

$$E(p,q)=\max\left(q^2-1,\left\lceil(q-1/2)(n-p-q)\right\rceil,
6\,\mathbf{1}_{n-p-q\ge3}\right).$$

For later shelves we can charge those tiles **together with** head $q$
at least $\tfrac34 q(n-p)$, since $x^2-1\ge\tfrac34 qx$ for every
$x\ge q\ge2$. After $c$ every head is at most $c$. At failure the
sum of the shelf heights through the first nonfitting head is at least
$n$. The remaining deficit after the head $c$ is therefore at least
$\tfrac34(n-c)\max(0,n-a-b-c)$. This is `tail_bound` in Lean.

## Arithmetic of the first three heads

We have obtained

$$D\ge a^2+b^2+c^2-3+E(a,b)+E(b,c)
+\max\left(0,\left\lceil\tfrac34(n-c)(n-a-b-c)\right\rceil\right).$$

For $7\le n\le12$, `small_check` verifies that this bound implies
$2D+4\ge n^2$ for all $2\le c\le b\le a$ with $a+b<n$.

For $n\ge13$, put $S=n-a-b$. Use one third of the first estimate in
$E(a,b)$ and two thirds of the second. Also
$c^2-1+E(b,c)\ge(c-1/2)(n-b)$. Thus $D+2-n^2/2$ is at least

$$F=a^2+b^2+\frac{b^2-1+(2b-1)S}{3}+
(c-1/2)(n-b)+\frac34(n-c)(S-c)-\frac{n^2}{2}.$$

Completing squares gives

$$\begin{aligned}
9360 F={}&5(39a-13b-12n+8)^2+13(20b-6n+17)^2\\
&+195(6c-2n-b+3a)^2+372n^2-4188n-7197.
\end{aligned}$$

The final quadratic is positive and increasing for $n\ge13$.
This contradicts $2D+4<n^2$ and proves the packing criterion.

## Verification and prior work

From this directory with Lean 4.33.1 and the pinned Mathlib run

```sh
lake exe cache get
sh reproduce.sh
python3 check_squares.py
```

[Lean](A226912.lean) uses integer lower-left corners and pairwise separation
of actual tiles. `SquareLists.pack` proves existence, `same_lists` proves
equality of the two sets, `finite_lists` establishes finiteness and
`stable` and `sharp` give the two cardinality statements. The product
interpretation is the ordinary partition expansion above. Replay includes
axiom checks and `leanchecker`.

The independent Python check constructs every deficit partition in
the 352 relevant entries through $n=13$ and checks occupancy cell by cell.
Supply [Heinz's table](https://oeis.org/A226912/b226912.txt) as an optional
argument to check the counts and the strict boundaries. On December 27,
2026, `python3 check_squares.py b226912.txt` matched all 352 entries and
seven strict comparisons. The file's SHA-256 was
`133947ec175c608dea41bf560282dfbe3f390937043fb352d134ee7ee6b9d571`.

[The underlying sequence A034295](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A034/A034295.seq) explains the
size-list convention. [Meir and Moser (1968)](https://doi.org/10.1016/S0021-9800%2868%2980047-X)
give a classical sufficient packing condition in terms of area and the
largest side. Here the weight is reduced by one for every nonunit tile.
Searches by identifier, the proposed row shift and integer square packing
on December 27, 2026 found no prior proof of this boundary.

Gribble recorded the row conjecture. Alois P. Heinz supplied the
numerical table. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex
developed the weighted estimate, formalized the proof, wrote the exposition
and ran the checks. Independent priority and statement review is pending.

The original [pull request #167](https://github.com/sarveshkapre/discoveries/pull/167) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
