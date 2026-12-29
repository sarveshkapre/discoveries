# A five-coefficient rule with two different futures

**This example depends on a changed starting condition.** A [different family
with five coefficients](../examples/quint/README.md) and the [six-coefficient
example](../checks/Counterexample.md) use the prescribed starting condition.

Use the coefficients \((-9,9,5,-1,-3)\), which sum to one. Translate all terms
and marks by minus one. With current position \(y\), gap \(d\) under consideration
and most recent and third-most-recent gaps \(g_1,g_3\), the proposed mark is
\[
v(d)=y-5g_1+9g_3-3d.
\]
A trial is accepted when it is unmarked and its proposed mark differs from
the trial and all chosen terms.

**Prescribed start.** From \(0,1,2,3\) the next choices are \(6,7,9,10,12\),
with marks \(-2,-3,5,23,8\), by substitution. At every multiple \(R\) of 3
from 12 onward the next terms are \(R+1,R+3\), with marks \(R+5,R-1\).
Indeed at the second choice \(R+2\) marks itself. The new marks fall in
residue 2, and the same pattern of the last three gaps is restored.
Thus the eventual gaps alternate between 1 and 2.

**One-unit change.** Replace the fourth starting term by 4, giving
\(0,1,2,4\). The sequence now has unbounded gaps. More precisely every
\(1+9\cdot3^j\), for \(j\ge0\), is a gap, and the lower and upper densities
are \(1/2\) and \(3/5\).

Take an endpoint \(X\) at which the last three gaps are \(1,3,G\) in
chronological order, \(G\ge10\), every existing mark is at most \(X\),
and neither \(X-5G+6\) nor \(X-3G+9\) has been chosen.
A short direct check starts this induction at zero-based index 117, where
\(X=230\), \(G=10\), the last four terms are \(216,217,220,230\), the greatest
mark is 221, and both 186 and 209 have been skipped.

```python
a = [0, 1, 2, 4]
F = set()
while len(a) < 118:
    p, q, r, s = a[-4:]
    x = s + 1
    while True:
        v = -9*p + 9*q + 5*r - s - 3*x
        if x not in F and v != x and v not in a:
            break
        x += 1
    a.append(x)
    F.add(v)
assert a[-4:] == [216, 217, 220, 230] and max(F) == 221
assert 186 not in a and 209 not in a
```

All offsets in this table are relative to \(X\).

| Choice | New mark | Rejected trials, by their marks |
|---:|---:|:---|
| 1 | \(-5G+6\) | — |
| 2 | 20 | — |
| 3 | \(9G-6\) | — |
| 6 | \(-2\) | 4 (self), 1 |
| 7 | \(-3\) | — |
| 9 | 5 | 8 (self) |
| 10 | 23 | — |
| 12 | 8 | 11 (self) |

The first mark is allowed by the hypothesis. Offsets \(-2,-3\) are in the
preceding gap. The choices skip 5 and 8. The remaining marks lie ahead.
Put \(Z=X+9G-9\). From \(R=X+12,X+15,\ldots,Z-3\), the next choices are
\(R+1,R+3\), with marks \(R+5,R-1\), as for the prescribed start. Offsets
20 and 23 are in the omitted residue class and the remaining distant mark
is \(Z+3\).

From \(Z\) choose \(Z+1\) with mark \(Z+5\). The next trial \(Z+2\) marks itself
and \(Z+3\) is already marked. The choice \(Z+4\) marks \(Z-4\), a hole.
Now \(g_1=3, g_3=2\) and the marks are \(Z+7-3d\).
For \(1\le d<3G-2\) these are \(Z+4,Z+1,Z-2,\ldots,X+7\), all chosen terms.
The next trial marks \(X+4\), an omitted term, and exceeds all previous marks.
Consequently
\[
G'=3G-2,\qquad X'=X+12G-7.
\]
The last three gaps are \(1,3,G'\). The two required skipped values are
\(X'-5G'+6=X-3G+9\) and \(X'-3G'+9=X+3G+8\). The first is skipped by
hypothesis, the second by the omitted residue class in the repeating region.
This completes the induction.

If \(n\) is the zero-based index of \(X\), the step adds
\(8+2(9G-21)/3+3=6G-3\) terms. Hence \(n/G\to3\) and \(X/G\to6\).
At the endpoint the density tends to \(1/2\), and immediately before the
next jump it tends to \(9/15=3/5\). Between them the number of chosen
terms grows at rate \(2/3\) up to a uniform bounded error, so the density
rises up to vanishing error, then decreases over the gap. This gives the
claimed lower and upper densities.

Run `python3 -B one_unit.py` for direct checks of the first 10,000 standard
terms and the first nine full induction steps from the altered start.
