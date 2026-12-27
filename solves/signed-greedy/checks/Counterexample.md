# A single sum-one greedy rule without an asymptotic density

**Theorem.** Under Definition 1.1 in [Hoàng Xuân Thanh's book, v2.1](https://zenodo.org/records/25410610), take the integer coefficients
$$
c=(-15,13,2,16,-12,-3).
$$
Their sum is 1, yet the sequence survives with unbounded gaps. More precisely, each of
$50,250,1250,6250,\ldots,50\cdot5^j,\ldots$ occurs as a gap. The lower and upper densities
are $3/8$ and $15/32$, respectively. Thus Conjecture 1.20 is false.

Here is the result in the book's original indexing. For every integer $j\ge0$, define
$$
N_j=213+\frac{375}{4}(5^j-1)+4j.
$$
Then
$$
a(N_j)=250\cdot5^j+250-2j,\qquad a(N_j)-a(N_j-1)=50\cdot5^j.
$$

Soon after each large jump, a choice leaves a mark far ahead. The sequence repeats the
gaps $1,2,3$ until it encounters that mark. A short change of pattern then forces a
jump five times as large.

**From 50 to 250.** Subtract one from each term. The jump
from 449 to 499 has size 50. Later the sequence reaches 1247. A trial $1247+d$
then makes the mark $1247-3d$. For $d=1,\ldots,249$, all these marks, from
1244 down to 500 in steps of three, are earlier terms. The next mark is 497,
inside the gap just before 499. So the first possible jump has size 250 and it
succeeds. We will show that this situation reproduces itself on a larger scale.

## The test and the starting point

Use $b_n=a(n+1)-1$ for $n\ge0$, so the initial terms are $0,1,2,3,4$.
Translation by one translates every mark by one because the coefficients sum to 1.
Write $y$ for the most recent term and $g_1,\ldots,g_4$ for the latest gaps, **most recent first**.
The trial $y+d$, for $d=1,2,\ldots$, makes the mark
$$
v(d)=y-16g_1+2g_3+15g_4-3d.
$$
Indeed, the five earlier arguments, read backwards, are
$y,\ y-g_1,\ y-g_1-g_2,\ y-g_1-g_2-g_3,\ y-g_1-g_2-g_3-g_4$.
In the dot product the coefficient of $g_2$ cancels. We accept the first trial
which is not already marked and whose new mark is neither that trial itself nor an
earlier term. After acceptance we retain the new mark, whether or not that mark has
occurred before. At any finite step sufficiently large trials make negative marks
and exceed all earlier marks, so the sequence survives.

We use the following induction hypotheses at a chosen term $b_n=X$.

* The four gaps in **chronological** order are $1,1,2,G$.
* All marks made so far are at most $X$.
* $G\ge50$ is even, $3\nmid G$, and $X<16G-14$.

They hold at $n=212, X=499, G=50$. Here is the entire finite check, in Python.
It uses the original six coefficients and calculates the first 213 translated terms.

```python
b = [0, 1, 2, 3, 4]
F = set()
while len(b) < 213:
    x = b[-1] + 1
    while True:
        p, q, r, s, t = b[-5:]
        v = -15*p + 13*q + 2*r + 16*s - 12*t - 3*x
        if x not in F and v != x and v not in b:
            break
        x += 1
    b.append(x)
    F.add(v)
assert b[-5:] == [445, 446, 447, 449, 499]
assert max(F) == 491
```

## One complete step of the induction

In each table all values are offsets from the indicated origin. The last column gives
the marks that reject the smaller trials, in order. Unless explicitly qualified, each
of these is a previously chosen term. The word "self" means that the mark equals the
trial itself. A dash means there is no smaller trial.

### Starting after the jump

With origin $X$, direct substitution gives the following nine choices.

| Choice | New mark | Rejection of earlier trials |
|---:|---:|:---|
| 1 | $-16G+14$ | — |
| 3 | $-2$ | 1 |
| 4 | $2G-2$ | — |
| 5 | $15G-13$ | — |
| 7 | 2 | 5 |
| 10 | $-2$ | 4, 1 |
| 11 | $-24$ | — |
| 13 | 8 | 11 |
| 16 | 8 | 14 (self), 11 |

The first mark is negative in absolute coordinates. The offsets $-2,-24$ are in the
empty gap immediately before $X$. The offsets 2 and 8 have been skipped. The two
large positive marks are beyond 16 and the induction hypotheses rule out any
interference from earlier marks.

### Repetition and the distant mark

Set $Z=X+15G-14$. Since $G$ is even, $Z-X\equiv4\pmod6$, as is 16.
For $R=X+16,X+22,\ldots,Z-6$, use origin $R$.

| Choice | New mark | Rejection of earlier trials |
|---:|---:|:---|
| 1 | $-4$ | — |
| 3 | $-2$ | 1 |
| 6 | $-2$ | 4 (self), 1 |

Indeed the preceding four gaps in chronological order are $3,1,2,3$ and this table
restores them. At $R=X+16$, the offsets $-4,-2$ are precisely the skipped offsets 12 and 14 from $X$. Every pass skips 2 and 4 from its own origin, restoring these two holes for the next pass. Thus all newly accepted marks here
are behind the current position. The only possible earlier obstructions are
$X+2G-2$ and $Z+1$. The first is inside the repeating region but avoids the choices.
The choices there have offsets $4,5,1\pmod6$ from $X$, whereas
$2G-2\equiv0$ or $2\pmod6$ because $3\nmid G$. This is where the nondivisibility
hypothesis matters. The second obstruction lies just beyond the region. We therefore
reach $Z$ exactly as prescribed.

### Interruption and the next jump

The next trial $Z+1$ is forbidden by the second distant mark. With origin $Z$
the next nine choices are as follows.

| Choice | New mark | Rejection of earlier trials |
|---:|---:|:---|
| 2 | $-7$ | trial 1 already marked |
| 3 | $-14$ | — |
| 4 | 20 | — |
| 5 | 34 | — |
| 6 | 18 | — |
| 8 | 1 | 4 |
| 9 | $-10$ | — |
| 10 | 7 | — |
| 12 | 7 | 10 |

The offsets $-7,-14,-10$ from $Z$ are $3,2,0\pmod 6$ from $X$. All three lie in the repeating region, where these residues are omitted.
Offsets 1 and 7 have been skipped and 18, 20 and 34 lie beyond 12. In particular,
all marks made so far are at most $Z+34$.

At $y=Z+12$ the last four gaps in chronological order are $2,1,1,2$, so
$-16g_1+2g_3+15g_4=0$. Thus the marks are
$$
v(d)=Z+12-3d.
$$
For $1\le d<5G$ these run through $Z+9,Z+6,Z+3,Z,Z-3,\ldots,X+1$.
Every one has already been chosen. Indeed the first table includes offsets
$1,4,7,10,13,16$ from $X$, the repeating table continues this progression
through $Z$, and the last table extends it to $Z+9$. All these trials fail.

For $d=5G$ the mark is $X-2$, in the preceding empty gap. The trial itself
exceeds $Z+34$ and is accepted. The new endpoint and gap are
$$
X'=X+20G-2, \qquad G'=5G.
$$
The chronological final gaps are $1,1,2,G'$ and every mark is at most $X'$.
The new gap remains even and prime to 3, and $X'<16G'-14$ follows from
$X<16G-14$. The induction is complete. This proves the stated gap progression,
which rules out eventual periodicity.

## Density

The number of new terms in one stage is
$$
n'-n=9+3\frac{15G-30}{6}+9+1=\frac{15G}{2}+4.
$$
Writing $G_j=50\cdot5^j$, summation gives the exact endpoints
$$
X_j=5G_j+249-2j,\qquad
n_j=212+\frac{15}{8}(G_j-50)+4j.
$$
In the original numbering, $a(n_j+1)=X_j+1$ and the preceding gap is $G_j$.
At these endpoints the ratio of the number of terms to position tends to
$(15/8)/5=3/8$. Immediately before the next jump, the last term in translated
coordinates is $X_j+15G_j-2$ and its index is $n_{j+1}-1$, giving the limit
$(75/8)/20=15/32$.

To check that these are the extremes, put $B(t)=\#\{n:b_n\le t\}$. For
$X_j\le t\le X_j+15G_j-2$, the two fixed end tables and the three choices per
six consecutive integers in the middle give, uniformly,
$$
B(t)=n_j+1+(t-X_j)/2+O(1).
$$
For integer $t$, the error is bounded in absolute value by 5. In the first
16 positions it reaches 1 at the end. Every complete block of six contributes
zero further discrepancy, and a partial block changes it by at most 1. The
last 12 positions contribute at most 3 additional units, as the last table shows.
Dividing by $t$ gives a function increasing in $t$ up to a uniform error
$O(1/X_j)$, since $n_j+1-X_j/2<0$ for sufficiently large $j$. During the empty
gap the count is constant, so the ratio decreases. Translation back to the original
sequence leaves both limits unchanged. This proves the density assertions.
In fact every intermediate density occurs as a subsequential limit, because the
change in the ratio at one integer tends to zero.

## What is verified

The argument for infinitely many stages is the induction above. The only finite input it requires is the initial state at $X=499$. The short Python loop above suffices to check it. The following files make it possible to check the work another way.

* [SeedBridge.lean](../lean/SeedBridge.lean) connects the scan through 500 to the greedy rule. [Counterexample.lean](../lean/Counterexample.lean) proves the infinite result, starting with the original positive terms. [Density.lean](../lean/Density.lean) proves the counting ratio has no limit. The precise endpoints above are a written proof.
* [check_counterexample.py](check_counterexample.py) computes the choices directly from the six coefficients, and matches each new term and mark through six further stages. It reaches $a(1464987)=3906488$ in the original indexing.
* [verify_counterexample.py](verify_counterexample.py) independently scans all integer candidates through 781490, comparing the entire accepted list to the prediction. It also checks the trial tables including rejected candidates. Its final table uses origin $E=Z+12$.
* Run both files with Python 3.9 or later, without optimization. The [recorded checks](verification.txt) use only the standard library.

These checks do not establish historical priority or independent peer review.
