# Two distance bounds for a shorter counterexample

A counterexample means an infinite greedy run for a sum-one rule whose gaps
are unbounded. The following arguments allow any fixed increasing seed.

Write the coefficients in order as $c_0,\ldots,c_h$, with $c_0c_h\ne0$.
Set $u=c_h,\ t=|u|,\ w=h-1$. Write $g_1,\ldots,g_w$ for the gaps immediately
before the endpoint $y$, most recent first. The trial $y+d$ makes the mark
$$
v(d)=y+\sum_{j=1}^w b_jg_j+ud,\qquad b_j=-\sum_{k=0}^{h-j-1}c_k.
$$
A rejected trial is an earlier mark, makes a mark on an earlier choice,
or marks itself. It can mark itself at most once at each step, since a
self-hit identical in $d$ ends the run. Bounded gaps imply eventual
periodicity by the finite state argument of [Thanh, Proposition 6.1](https://zenodo.org/records/25410610).

## Two necessary inequalities

**Theorem.** For a counterexample one must have
$$
K=\sum_{j=1}^w\max(b_j,0)\ \ge t.
$$
If $u>0$, one must also have
$$
N=\sum_{j=1}^w\max(-1-b_j,0)\ \ge t.
$$
In particular, a positive final coefficient requires contributions from
two different earlier gaps, in opposite directions.

**A counting observation.** Work up through a succession of record gaps
$G\to\infty$, so that all gaps in the prefix, including the seed, are at
most $G$. Put $C=\sum |c_j|$. A block of span $L$ ending at $x$ marks a
number at distance at most $CL$ from $x$. For every current term $z$ in
the prefix, the number of earlier blocks marking $[z+\delta G,\infty)$
is bounded in terms of $\delta>0$ and the rule. Such a block lies inside
$[z-(C+1)hG,z]$ and has span at least $\delta G/C$. The sum of these
spans is at most $h$ times the length of that interval, by counting
each elementary gap. These bounds hold uniformly in $z$.

**The local inequality.** Consider any sequence of gaps following $z$ in
these prefixes. Pass to a subsequence with the gap divided by $G$ tending
to $s>0$, and preceding normalized gaps tending to $x_1,\ldots,x_w$.
Let $B=\sum b_jx_j$ and $L=\sum x_j$. All but a bounded number of trials
in each compact subinterval of $0<d/G<s$ mark earlier choices, by the
counting observation. The interval traced by $B+u(d/G)$ must lie at
or to the left of $-L$. Indeed, there are only $w+1$ earlier choices
from the earliest of the last $w+1$ terms through $z$, and no earlier
choices to their right. Any open subinterval mapping strictly to the right
of $-L$ would require arbitrarily many distinct such choices. Hence
$$
\sum_{j=1}^w (b_j+1)x_j+\max(u,0)s\le0. \tag{1}
$$
Taking $s=1$ at the record and using $0\le x_j\le1$ proves the claim for $N$.

**Forward marks.** Uniformly for every completed block through the record,
its mark lies at most $(K+o(1))G$ ahead of its endpoint. Otherwise pass
to a subsequence of offending blocks with all their normalized gaps
converging. If the last gap has positive limiting length $s$, the normalized
mark minus endpoint is $B+(u-1)s\le -L-s$ by (1). If it tends to zero,
the bound follows from $B\le K$.

**A repeated state.** Suppose $K<t$ and choose $0<\epsilon<1$ with
$t(1-\epsilon)>K$. Among the rejected trials in $[\epsilon G,G)$ at the
record, all but a bounded number have marks among the earlier terms. Their
smallest and largest such marks $l,r$ are chosen terms, with
$r-l=t(1-\epsilon)G+O(1)$. All consecutive gaps in $[l,r]$ are at most
a fixed constant $D$, since only boundedly many entries of this progression
can be missing.

Choose $\eta>0$ with $K+2\eta<t(1-\epsilon)$. Every block starting
before $l$ ends at or before $l+hD$ because $l$ itself is chosen. By
the uniform bound, no such block can mark any term beyond
$l+(K+\eta)G$ for large $G$. The interval from this last point to $r$
contains arbitrarily many transitions with gaps at most $D$. At each
term there before $r$, pending marks are within $ChD$. All trials through the next
accepted distance need only the last $w$ gaps and membership of chosen
terms within $(t+\sum|b_j|)D$ backwards. Two of these finite states
repeat. Their intervening accepted steps and all smaller rejections then
repeat indefinitely, contradicting the subsequent record $G>D$. This
proves the first inequality.

## Two improvements

**A positive last coefficient needs $N>t$.** At a record let $x_0=1$,
and let $x_i$ denote the limiting normalized gap $i$ places earlier,
passing to a diagonal subsequence. At any $x_n>0$, (1) applies with any
fixed $m\ge w$ in place of $w$, using $b_j=0$ beyond $w$. Just count
the last $m+1$ choices in the same proof. When $u=t$ this gives
$$
 t x_n + \sum_{j=w+1}^m x_{n+j}
 \le \sum_{j=1}^w\max(-1-b_j,0)x_{n+j}.
$$
Suppose $N=t$. At $n=0$ equality forces every $x_j$ with $b_j<-1$ to
equal 1 and every $x_j$ with $j>w$ to equal 0. Fix one index $j$ of
the first kind. The same argument at $n=j,2j,\ldots$ forces every
$x_{kj}$ to equal 1, a contradiction.

**When $u<0$ and all $b_j\ge0$, at least one $b_j$ must be at least $t$.**
Indeed (1) forces every gap of positive limiting length to have its $w$
immediate predecessors of limiting length zero. Therefore at most one
of the $w$ gaps in a limiting block can have positive length. In the proof
of the forward bound above, we can replace $K$ by $\max(0,b_1,\ldots,b_w)$
throughout. For example, $(-2,1,-1,6,-3)$ has $K=5$ but its largest lag
coefficient is only 2. Its gaps are eventually periodic.

The files [Balanced.lean](lean/Balanced.lean) and [Peak.lean](lean/Peak.lean)
prove the two implications for the prescribed initial terms. They work
with finite intervals in place of the subsequences used here. The first
tracks a short chain of nearly maximal gaps. The second uses the fact
that successive hits on earlier choices move strictly to the left.
