# Can a shorter rule work at the same height?

**Six is the minimum at height at most 16.** The ordinary six-entry list $(-15,13,2,16,-12,-3)$ has unbounded gaps.
Every surviving sum-one rule with nonzero endpoints, at most five entries and coefficients between
$-16$ and $16$ has eventually periodic gaps. The computation goes farther
for lengths three and four. Pairs of any height follow from the pivot argument
below.

| Length | Maximum absolute coefficient | All rules | Excluded by proof | Period witnesses |
|---:|---:|---:|---:|---:|
| 3 | 51 | 7,753 | 7,371 | 382 |
| 4 | 20 | 43,440 | 39,430 | 4,010 |
| 5 | 16 | 662,864 | 562,986 | 99,878 |
| Total | | 714,057 | 609,787 | 104,270 |

These are nested extensions of the earlier boxes. Each list is counted
once. This establishes minimal length **at height 16**. The least length
without any height restriction is between three and five. See the
[five-coefficient construction](../../examples/quint/README.md) for the upper bound.

The unusually long example $(-15,-13,16,16,-3)$ explains why a long run
alone is inconclusive. It has an eventual gap period of exactly
$246\,632\,048\,701$. The direct replay compares states after 2,538 choices
and after another $246\,632\,048\,701$ choices. The values there are 4,511
and $433\,287\,048\,216$. The difference is $433\,287\,043\,705$, coprime
to the number of steps. The average gap in a periodic tail is a ratio
with denominator dividing any period. The reduced denominator therefore
proves minimality of this period. No other certified period in the table
is larger. We do not assert this maximum among the analytically excluded
rules or minimality of the prefix.

## The claim being tested

Use [Hoàng Xuân Thanh, Definition 1.1 and Conjecture 1.20](https://zenodo.org/records/25410610).
A list $c_0,\ldots,c_h$ has integer entries of sum one and nonzero endpoints.
Start at $1,\ldots,h$. Each consecutive block of $h+1$ choices marks its
dot product with the list. Accept the least larger integer avoiding earlier
marks for which the new mark avoids every choice, including that integer.
Marks may coincide. A surviving rule accepts infinitely many choices.
Translating the entire history and all marks preserves these decisions.

Write $u=c_h$, $t=|u|$, $C=\sum|c_i|$ and
$b_j=-\sum_{k=0}^{h-j-1}c_k$ for $1\le j<h$. With current endpoint $y$
and recent gaps $g_j$ in reverse time order, a trial $y+d$ marks

$$
 y+\sum_{j=1}^{h-1}b_jg_j+ud .
$$

An infinite sequence with bounded gaps has eventually periodic gaps
[Thanh, Proposition 6.1]. To see this, a mark is within $C$ times its
block span of the block endpoint. With bounded gaps all trials up to
the first success are therefore decided by bounded windows of choices
and marks and the recent gaps. Two identical states give identical future
relative steps. There are only finitely many states.

## Why the four analytic tests suffice

Suppose the gaps are unbounded. Take record gaps $G\to\infty$ and study
their prefixes through the right endpoint of each record. At any endpoint
$z$ in such a prefix and any fixed $\delta>0$, only boundedly many earlier
blocks can mark positions above $z+\delta G$. Each has span at least
$\delta G/C$ and lies inside $[z-(C+1)hG,z]$. Their spans sum to at most
$h$ times the length of that interval, by counting each elementary gap.
A self-hit can exclude at most one trial at a step of a surviving run,
since two coincidences of affine functions imply equality everywhere.

At the start of the record gap the trials $\epsilon G\le d<G$ thus
mark a progression of step $t$ with only boundedly many missing choices,
for any fixed $0<\epsilon<1$. In particular there must be arbitrarily
long complete progressions.

1. **Pivot.** Suppose at most one coefficient before $u$ is nonzero
   modulo $t$. Choose that index as the pivot, or any prefinal index
   when $t=1$. Its coefficient is congruent to one. Take a chosen
   progression of step $t$ and length $2Ch+1$ with midpoint $z$.
   Place $z$ at the pivot of a consecutive block. All other block
   entries are within $ht$ of $z$. Its mark is within $Cht$ of $z$
   and congruent to $z$ modulo $t$. This marks a choice, a contradiction.

2. **Parity.** Let $t=2$ and length at most five. The only case left
   has three odd prefinal coefficients. Translate the middle of each
   long progression to zero. By taking successively larger centered
   windows and a diagonal subsequence one obtains a two-sided chosen
   set containing every even integer. Every mark avoids it since a
   violation would occur in a fixed window. Record 1 for an even choice
   and 0 for an odd choice. No two zeros are adjacent. All marks are
   odd, so the three bits at odd coefficients sum to zero modulo two.
   If these indices span three, reversing the word if necessary gives
   $p_{i+3}=p_i+p_{i+2}$ modulo two. A zero must occur. Its successor
   is one, and the next bit must be one since otherwise the recurrence
   would force two zeros. The resulting word begins $01110100$, impossible.
   If the span is two, the recurrence $p_{i+2}=p_i+p_{i+1}$ forces a
   rotation of the repeated word $110$. After even translation the
   chosen residues modulo four are $0,2,3$. Three consecutive blocks
   mark only residue 1. Their marks sum to 3 modulo four, but each
   column of these blocks sums to 1 modulo four and the coefficients
   sum to one. This is a contradiction.

3. **Forward reach.** Put $K=\sum_j\max(b_j,0)$. To justify the test
   $K<t$, first consider any gap in the prefixes whose size divided by
   $G$ tends to $s>0$. Pass to a subsequence where $g_j/G\to x_j$,
   and put $B=\sum b_jx_j$ and $L=\sum x_j$. For trial sizes in any
   compact subinterval of $0<d/G<s$, all but boundedly many marks must
   hit earlier choices. Only $h$ choices lie between the earliest input
   of the block and the current endpoint, endpoints included. The marks
   are distinct. Thus the segment traced by $B+u(d/G)$ lies at or to
   the left of $-L$ in the limit. Consequently
   $B+L+\max(u,0)s\le0$.

   It follows that every mark lies at most $(K+o(1))G$ forward of its
   completed block endpoint, uniformly throughout each prefix. Indeed,
   a violating subsequence has a further subsequence with a limiting
   last gap ratio $s$. For $s>0$ the normalized displacement is
   $B+(u-1)s\le-L-s$. For $s=0$ it is $B\le K$.

   Choose $\epsilon$ with $t(1-\epsilon)>K$. The progression at the
   record gives an interval between its extreme chosen points of length
   $t(1-\epsilon)G+O(1)$ and all gaps inside are bounded by a constant
   $D$ independent of $G$. Blocks starting before its left endpoint
   finish within $hD$ of that endpoint or earlier. Their marks expire
   before a final segment whose length still tends to infinity.
   In that segment keep recent gaps, the pending marks within $ChD$
   and choices back to $(t+\sum|b_j|)D$. All trials through the next
   successful gap use just these data. Two states repeat and this forces
   the intervening choices to repeat forever. The later record is impossible.

4. **Backward reach.** When $u>0$ the preceding inequality with $s=1$
   and $0\le x_j\le1$ gives $\sum_j\max(-1-b_j,0)\ge t$. Thus a smaller
   sum rules out the list.

The two distance tests use strict inequalities. The tests exclude
nonperiodic surviving runs. Some lists with $u=1$ can stop.

## Why the remaining rows work

A row contains the length, the coefficients in order, the number $n$ of
chosen terms through the first boundary, and a positive number $p$ of
additional choices. At both boundaries compare the recent gaps, the
relative positions of all selected integers within the greatest backward
reach of any query in that block, and all unexpired marks. These suffice
for induction on trials through the block. A backward query from an interior
point reaches no farther behind the first boundary than the recorded
distance. Earlier marks to the left of a boundary can never bar a later
trial. The state agrees again after $p$ choices, proving periodicity by
iteration. A row makes no claim about a least period unless separately proved.

The two implementations use different coordinates. The direct checker
evaluates the signed linear expression. The other reconstructs the mark
from gaps and prefix sums. All buffer ranges are checked. The additional
long-record checker periodically translates absolute coordinates, uses
an unsigned word for the dot product and records the absolute displacement
separately. Its coefficients have magnitude at most 16. Its last four
arguments lie at most $3D,2D,D,0$ behind the endpoint, and the trial at
most $D$ ahead, with $D=4096$. The sum-one identity bounds the displacement
by $112D$. The translated endpoint remains between $128D$ and $384D$.
Thus the modular word calculation returns the exact translated coordinate,
even with negative coefficients.

## Reproduce

Use Python 3.9 or newer and a recent Clang or GCC with signed overflow
instrumentation. All commands start in this directory.

```sh
python3 -IB verify.py
python3 -IB verify.py --longest
python3 -IB verify.py --full
```

The first recomputes coverage, checks an independent count by inclusion
and exclusion, rejects several intentionally damaged certificates and runs
a 40-row sample. It checks the recorded coprimality without replaying the
long record. The second replays that example with three programs.
The last covers 4,534,289,915,391 terms, including the seed of each row.
This can take many hours. To divide the full verification among workers
use `--full --shard INDEX COUNT` with indices from 0 through COUNT minus
one. Every worker redoes the coverage tests.

The original verification used separate batches. The earlier tables
through height 14 used the two general checkers. For the additional
heights a state search in gap coordinates was followed by an independent
direct replay using original coefficients. The supplied general checkers
can reproduce the merged table. The older counts and the new batches are
reconciled in `batches.txt`. The computation is separate from Lean.
