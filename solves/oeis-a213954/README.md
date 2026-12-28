# Complete induced paths in a three-wide strip

Christopher Hunt Gribble counted paths by starting cell in [A213954](https://oeis.org/A213954) on June 30, 2012 and by final cell in [A214121](https://oeis.org/A214121) on July 4. We settle the displayed laws for both arrays using one transfer. Three start formulas need a change of column.

## Statements and corrections

On an $n\times3$ grid of vertices, a path is simple and no two nonconsecutive vertices on it are adjacent. In [Gribble's program](https://oeis.org/wiki/Complete_non-self-adjacent_paths%3AProgram), complete means that **the final vertex** has no legal next step. The start can be extendable. Paths are ordered.

Write $S_k(n)$ and $E_k(n)$ for the counts with prescribed start and end respectively. In the displayed quarter of the rectangle, column $i$ of the board (counting from 0) has side index $2i+1$ and middle index $2i+2$. Use the residual

$$D f(n)=f(n)-2f(n-1)-f(n-4).$$

The [printed start laws](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A213/A213954.seq) use $S_1(n-4)$ in **every** column. For $k=2,3,4$, the left sides as printed give

| $k$ | $n$ | Computation | Residual |
|---|---|---|---:|
| 2 | 6 | $68-2(32)-3$ | 1 |
| 3 | 10 | $1003-2(476)-77$ | −26 |
| 4 | 8 | $146-2(72)-17+8$ | −7 |

Use $S_k(n-4)$ instead. Here are the corrected start laws and all the side laws of the [end entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A214/A214121.seq). The last column specifies an inclusive lower bound, with no upper bound.

| Sequence $f$ | $Df(n)$ | From $n$ |
|---|---|---:|
| $S_1$ | $2$ | 6 |
| $S_2$ | $0$ | 6 |
| $S_3$ | $0$ | 10 |
| $S_4$ | $-8$ | 7 |
| $E_1$ | $8$ | 8 |
| $E_3$ | $-2(n-7)$ | 9 |
| $E_5$ | $-8(n-7)$ | 10 |
| $E_7$ | $-20(n-8)-8$ | 11 |
| $E_9$ | $-46(n-9)-30$ | 13 |
| $E_{11}$ | $-104(n-10)-84$ | 15 |
| $E_{13}$ | $-226(n-11)-202$ | 15 |

Also $E_2(n)=2(n-2)$ for $n\ge2$, and every interior middle vertex has zero end count.

## From paths to column masks

Mark the prescribed endpoint. A set of occupied cells represents exactly one path of the desired kind if it satisfies the following tests.

1. Occupied columns form an interval. Each pair of consecutive occupied columns shares an occupied row.
2. In the induced graph the mark and one other vertex have degree one, and every other occupied vertex has degree two.
3. At the chosen **final** endpoint, every adjacent empty cell touches some other occupied cell.

Necessity is immediate, including the shared row because a path must cross the cut between columns. For sufficiency, the degree test gives one path and possibly separate cycles. In a cycle's leftmost column, a cycle vertex must have a vertical neighbor on the cycle since it can have at most one right neighbor. Two vertically adjacent occupied cells in a three-cell column leave no room there for a different component. No occupied column can precede this one since the shared row would connect to the cycle. Now the same argument applies from the right. In each intervening column a cycle uses at least two cells, because it has to cross the preceding cut at least twice. Two cells in a column of height three always exclude a different component there. This leaves no room for the path, a contradiction. The mark and its role fix the orientation of the resulting induced path. A singleton cannot be complete on these boards.

## A finite check that propagates

[A213954.lean](A213954.lean) uses three-bit masks. `tryColumn` sees the previous, current and next masks, so it knows the induced degrees. A flag forbids restarting after an empty column. Another counts endpoints other than the mark. The left neighbor of a stop is blocked if it is occupied, outside the board or adjacent to occupancy in its own or the preceding column. The mask `safe` records those rows. Vertical tests use the three visible columns. The mask `need` defers the right test to the next column. Requiring a zero next mask at termination supplies the right wall, where there is no step to test. Each mask sequence is generated once.

For each state $s$ after the mark let $F_s(r)$ count completions by $r$ more columns. At $r=0$ test for the wall and exactly one unmarked endpoint. For $r+1$ sum $F_t(r)$ over successors $t$. Define

$$G_s(j)=F_s(j+4)-2F_s(j+3)-F_s(j).$$

The certificate contains a closed list of states for each role and $F_s(0),\ldots,F_s(10)$. Lean checks closure, initial values, all ten updates and

$$G_s(6)-2G_s(5)+G_s(4)=0$$

for **every** state. Increasing the index once sums this very identity over successors. Induction gives zero second difference for every $j\ge4$, including for the sum over possible states at the mark. The residual is therefore affine beyond the initial range. `base_cases` evaluates the marked prefixes and checks the applicable residuals through $j=6$. For a mark in column $i$, the board length in this identity is $n=j+i+5$. Two consecutive values fix the affine part, giving the eleven laws above.

The boundary-middle count follows by the same homogeneous relation and its initial values. The interior-middle result uses a separate closed set before the mark. A middle stop after at least one preceding column never admits even one more column.

## Verification and prior work

Run from this directory with Lean 4.33.1, the pinned Mathlib revision and Python 3.10 or later.

```sh
lake exe cache get
sh reproduce.sh
python3 check_tables.py
python3 check_paths.py
```

The written argument identifies paths with the local mask rules. Lean proves `Gribble.printed_errors`, `Gribble.recurrence`, `Gribble.middle` and `Gribble.boundary` for that transfer. The tables are checked by the kernel. The first Python script regenerates them. The second grows ordered paths directly, without the mask argument. It matches all 70 displayed start counts through $n=11$ and 82 end counts through $n=12$.

Gribble supplied the question, enumeration and numerical data. Searches on December 28, 2026 across both identifiers, related entries, author, path description, initial counts, GitHub, Left to Solve, publication indexes and web results found no previous proof of these endpoint laws. Results about maximum path length address a different statistic. Independent review pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
