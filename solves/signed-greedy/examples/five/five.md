# A five-coefficient rule with 206,815,004 terms before its alternating tail

All indexing is one-based, starting with $1,2,3,4$. The ordinary rule
$(13,-13,-17,21,-3)$ has largest gap $85,159,067$, after which it settles
permanently into gaps $1,2,1,2,\ldots$. Explicitly, if $N=206815004$,
$X=413629963$, then for every $j\ge 0$,

$$
a(N+2j)=X+3j,\qquad a(N+2j+1)=X+3j+1 .
$$

Thus its density is $2/3$. The first gap in the periodic tail is the gap
from $a(N)$ to $a(N+1)$. The preceding gap exceeds 2, so even allowing
a longer period cannot move the start back by one gap.

## Why the jumps stop

At current term $y$, write the latest three gaps in reverse order as
$g_1,g_2,g_3$. The trial $y+d$ creates the mark

$$
v=y+17g_1-13g_3-3d .
$$

It succeeds if the trial is unmarked, $v$ differs from the trial, and
$v$ is not an earlier term. Duplicate marks are permitted.

Suppose at term $X=a(n)$ the last gaps in chronological order are $t,1,G$,
where $t\in\{2,3\}$, $G\ge84$, all completed marks are at most $X$,
and $X+34-13G<1$. Define
$D=17G-13t-3=3h+r$, $0\le r<3$, and $M=X+D$.

The first three accepted terms are $X+1,X+3,X+4$, making marks
$M,X-1,X+34-13G$, respectively. The skipped trial $X+2$ would mark itself.
The second mark is inside the gap of size $G$ and the third is nonpositive.

Until a trial hits $M$, the pattern continues through $z=X+3j$ and $z+1$.
At $z+1$ the gaps in reverse order are $1,2,1$ for $j\ge1$.
The trial $z+2$ marks itself, and $z+3$ creates the mark $z-1$ in a hole.
At $z$ for $j\ge2$ the gaps are $2,1,2$. The trial $z+1$ creates the
future mark $z+5$. All ordinary marks in this pattern, apart from $M$
and the exceptional third mark, are congruent to $X+2$ modulo 3. Thus they
can never obstruct the pattern. If $r=2$, the same holds for $M$ and the
pattern continues forever.

## The two transitions

If $r=0$, the last regular term before the interruption is $M-2$.
After that the choices and marks are

| New term | New mark |
|---|---|
| $M+1$ | $M-7$ |
| $M+3$ | $M+20$ |
| $M+4$ | $M+21$ |
| $M+4+(h-5)$ | $X-3$ |

The trial $M-1$ marks itself, $M$ is marked, and $M+2$ was marked
from $M-3$. No previous mark blocks the displayed terms. $M-7$ is a hole.
At $M+4$ the mark is $M-18-3d$. As $d$ runs from 1 through $h-6$, these
are chosen terms in the progression $X+3j$, ending at $X$. The next mark
is $X-3$, inside the large gap. The new large gap $h-5$ carries the term
beyond all previous marks. The new parameters are

$$
(n',X',G',t')=(n+2h+3,\ M+4+(h-5),\ h-5,\ 2).
$$

If $r=1$, the last regular term is $M-1$. The choices and marks are

| New term | New mark |
|---|---|
| $M+2$ | $M-2$ |
| $M+3$ | $M+37$ |
| $M+3+(h-1)$ | $X-2$ |

The trial $M$ is marked and $M+1$ was marked from $M-4$.
The mark $M-2$ lies in a hole. At $M+3$ the mark is $M-6-3d$.
For $1\le d\le h-2$ these are chosen terms of the form $X+3j+1$,
ending at $X+1$. The next mark lies in the large gap. The new parameters are

$$
(n',X',G',t')=(n+2h+3,\ M+3+(h-1),\ h-1,\ 3).
$$

In both cases, the only new marks beyond $M+2$ before the jump are the
ones listed in the tables. Both new gaps exceed $37$.

## Two ways to check the arithmetic

The short computation in [jump.py](jump.py) tests the original rule through
term 198 and finds the last four terms $307,310,311,395$, largest mark 345,
and largest gap 84. It checks every hypothesis of the two transitions at
each subsequent stage. The successive $(G,t,r)$ are

| $G$ | $t$ | $r$ |
|---:|---:|---:|
| 84 | 3 | 0 |
| 457 | 2 | 0 |
| 2575 | 2 | 0 |
| 14577 | 2 | 1 |
| 82592 | 3 | 1 |
| 468006 | 3 | 0 |
| 2652015 | 2 | 1 |
| 15028074 | 3 | 0 |
| 85159067 | 2 | 2 |

The last row has $D=1447704110$. As a separate check,
[check_five.cpp](check_five.cpp) uses the original dot product and tests
every candidate through $413629963$. It does not use the jump recurrence.
The [replay output](replay.txt) confirms the terminal state and the largest gap.
The direct replay and the $r=2$ argument alone suffice for the result.
