# Why unbounded gaps require marks far ahead

This result concerns the prescribed initial conditions of Thanh's Definition 1.1.
Let \(c_0,\ldots,c_{m-1}\) sum to one, with nonzero endpoints. Put
\(u=c_{m-1}\), \(t=|u|\), \(n=m-2\), and
\(p_j=\sum_{i=0}^j c_i\). A completed block ending at \(x\) has mark \(v\).
Call \(\max(0,v-x)\) its forward distance.

**Proposition.** On a surviving run, eventual periodicity is equivalent to bounded
forward distances. More precisely, suppose the completed blocks *before* some step
have forward distances at most \(K\). Define
\[
R=t^2+t\sum_{j=0}^{n-1}|p_j|,\qquad
B=t^n 2^{R+1+K}.
\]
Then the gap \(G\) at that step satisfies \(G\le K+2B+2n+2\).

**Proof.** Let \(y\) be the preceding term. Suppose the proposed bound fails.
Every trial \(y+d\) with \(K<d<G\) lies beyond all earlier marks. Its own
mark \(v(d)\) is affine in \(d\) with nonzero slope \(u\). At most one trial marks
itself. Indeed, if \(u=1\), even one self-hit would force every trial to mark
itself and the run would die. The other rejections must all mark previously
chosen terms. Removing at most one index leaves a consecutive string of length
at least \(\lceil(G-K-2)/2\rceil>B+n\). Its marks, in increasing order, form an
arithmetic progression of chosen terms with difference \(t\).

All consecutive gaps between the two extremes of this progression are at most
\(t\). At each chosen term \(z\) in this interval after the first \(n\) chosen terms
of the interval, keep the following data relative to \(z\).

* The previous \(n\) gaps.
* The membership of chosen terms in \([z-R,z]\).
* The pending marks in \((z,z+K]\), which comprise every pending mark at that step.

There are at most \(B\) states. For \(1\le d\le t\), the test at \(z+d\) is determined
by the state. Indeed its mark minus \(z\) is \(ud\) minus the sum of the previous
\(n\) gaps weighted in chronological order by \(p_0,\ldots,p_{n-1}\). It can therefore
look back at most \(R\). For an accepted gap within the interval the next state is
obtained by translating the old data, appending the term and retaining the new
mark if it is still ahead. No earlier unrecorded term enters the backward interval
as the endpoint moves right.

The progression provides more than \(B\) such states. Two agree, and every
transition from the first to the second has gap at most \(t\) and produces no mark
beyond distance \(K\). These very transitions repeat indefinitely. At each replay
the data suffice for every trial through the recorded successful one, including
its new mark, so no assumption about later forward distances is required. In
particular the proposed gap \(G>t\) cannot occur. This proves the bound.

For a uniform \(K\), the bound gives bounded gaps, hence eventual periodicity by
Thanh's Proposition 6.1. Conversely, bounded gaps bound every mark displacement by
the identity \(v-x=-\sum_{j=0}^{m-2}p_j g_j\), where the \(g_j\) are the block's
gaps in chronological order. This proves the equivalence.

**Corollary.** If the proper prefix sums \(p_0,\ldots,p_{m-2}\) are all nonnegative
or all nonpositive, the run survives and its gaps are eventually periodic.
Consequently a counterexample among triples must have its first and last
coefficients of the same sign, with \(|u|>1\) after applying the pivot theorem.

For nonnegative prefix sums the identity gives \(v<x\) because \(p_0\ne0\).
Thus \(K=0\) works and the preceding result applies. For nonpositive prefix sums
one has \(v>x\), so only earlier marks reject trials. In either case survival
follows because the self-hit is impossible and the nonzero slope leaves only
finitely many trials marking previous terms.

For completeness set \(C=\sum |c_i|\) and \(h=m-1\). At a record gap \(G\)
with preceding term \(y\), every earlier block has span at most \(hG\), and a
block of span \(s\) ending at \(x\le y\) marks a position at most \(x+Cs\).
Thus a mark in \([y+G/2,y+G)\) comes from a block of span at least \(G/(2C)\)
lying in \([y-(C+1)hG,y]\). Each elementary gap belongs to at most \(h\) such
blocks. Their spans sum to at most \((C+1)h^2 G\), so there are at most
\(2C(C+1)h^2\) of them. They must mark all \(\lfloor G/2\rfloor\) trials in that
half-interval. This bounds every record gap, giving periodicity in the other case
as well.

The nonnegative-prefix conclusion includes, for instance, \((2,2,-3)\),
which fails the modular pivot hypothesis. No claim of priority is made here.
