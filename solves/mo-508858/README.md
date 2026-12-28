# Thirty visits are optimal for the 27-dot grid

**Answer to the $k=3$ case of [Marco Ripà’s question, 7 March 2026](https://mathoverflow.net/questions/508858).** A polygonal chain of 13 straight segments covering $G=\{0,1,2\}^3$ can make at most **30** visits to grid points, and the bound is attained.

The vertices may be anywhere in $\mathbb R^3$. Self-intersections and retracing are allowed. Count each passage through a point, so a bend at a grid point is one visit. Leaving and later returning adds another. This is the convention in the question’s four-segment nine-dot example. We determine $M(G_3^3)$ only.

## Attainment

Ripà’s [construction](https://arxiv.org/abs/2401.10163) already gives the lower bound in the question. Here is a directly checkable witness, listing the 14 successive vertices.

```text
(2,2,2)  (2,2,-1)  (-1,-1,2)  (2,2,2)  (0,0,0)
(0,3,0)  (0,0,3)   (3,0,0)    (0,0,0)  (0,3,3)
(3,0,0)  (0,3,0)   (3,0,3)    (0,0,0)
```

The origin occurs three times, the opposite corner twice and every other point once. [Lean](MO508858.lean) counts the start and the hits on the 13 half-open segments $(a,b]$. Each step has a coordinate difference dividing 6. Hence any grid hit at parameter $0<t\le1$ has $6t$ integral, so six tests per segment suffice.

## Why turns in continuous space give a finite test

Call a segment **thin** if it meets at most one grid point. A **run** is a nonempty string of consecutive non-thin segments. There are at most three distinct points on a segment, by projection to a coordinate in which it moves. An ordered list of two or three hits will be called an arc.

There are $27\cdot26=702$ arcs. Choose the first and last points. There is a third point precisely when their midpoint is integral. If an arc uses just two adjacent points along a three-point line, a segment realizing that arc must stop short of the omitted third point.

For disjoint consecutive arcs with extreme points $a,b$ and $c,d$, their joint must satisfy

$$
b+t(b-a)=c-s(d-c),\qquad t,s>0.
$$

A grid joint would be shared, so both inequalities are strict. Parallel supporting lines cannot work. Coincident lines would contain at least four grid points. For nonparallel lines, solve any nonsingular two-coordinate projection, check the third coordinate and reject an extension reaching another grid point. All determinants are integral. This test includes nonintegral and arbitrarily placed turns.

### First finite check

Within a run, take two three-hit arcs with only two-hit arcs in between. **Some grid point occurs twice in the interval, counting the lists before identifying joints.**

To test the contrary, start from each of the 98 oriented triples. Keep the last arc and the set of points seen. Follow the disjoint transitions above, rejecting an arc meeting that set. A subsequent triple would refute the claim. The successive nonempty frontier sizes in `check_gaps` are

```text
98  240  360  624  696  336  48  24
```

The next frontier is empty and no triple is reached. This check is independent of the length 13.

## What a cover forces

A run of length $L$ covers at most $2L+1$ distinct points. Indeed if there are $f>0$ triples, there are $2L+f$ raw hits. Between successive triples at least one hit is a repeat, by the first check. Charge such a repeat to a segment strictly after the earlier triple and at or before the later one. These $f-1$ charges are disjoint. With no triples the stronger bound $2L$ holds.

Suppose there are $c$ thin segments and $r$ maximal runs. Then

$$
27\le c+\sum_{i=1}^r(2L_i+1)
=26-c+r\le27.
$$

Equality is compulsory throughout. Thus $r=c+1$, every thin segment contributes one new point, every run covers exactly $2L+1$ points and different runs have disjoint point sets. Within a run there is exactly one raw repeat per gap between successive triples and none elsewhere. The charges explain the `loss` variable in the Python search.

In particular consecutive arcs share at most one point. This also follows by applying the run bound on either side of the join. If they share one, it must be the last point of the first arc and the first of the next, at their joint. For distinct supporting lines this follows from uniqueness of the intersection. For coincident lines, the only possibility with one common hit is two adjacent pairs on opposite sides of the middle grid point. Write the three positions as $-1,0,1$, and let the two pairs be $(-1,0)$ and $(0,1)$ as sets. Neither segment can include the other outer point, so the joint is strictly between $-1$ and $1$. A negative joint would lie strictly between the first segment’s two hits, contradicting that it is an endpoint. A positive one would do the same for the second. Thus only 0 works.

### The repeat budget

Let $J$ count shared joints in a tight run. Its gain in visits beyond the distinct points is $g=f-1-J$. Define its cost to be $L-1-2g$. With letters $F$ for three hits and $B$ for two, this equals

* one for each end of type $B$, counting both ends even for a single arc,
* plus one for each equal-letter adjacency,
* plus two for each grid joint except an $FF$ joint.

To verify the identity, count incidences of $B$ with adjacent positions. Every $FF$ joint is shared by the first check. In particular each cost is nonnegative. For at least 31 visits the gains would sum to at least four, so

$$
\sum_i (L_i-1-2g_i)\le (13-c)-(c+1)-8=4-2c.
$$

Only $c=0,1,2$ can occur.

## Second finite check

Enumerate tight runs of length at most 13 and cost at most four. During extension the cost excluding the final $B$ charge can only increase. Retain the length, gain and covered-point mask of each completed run. These suffice because we **relax** each thin separator to an arbitrary new grid point, with no geometric restrictions on its two turns.

For each $c$ test for $c+1$ disjoint masks with lengths summing to $13-c$ and gain at least four. No such family exists. There is no eligible single run, and the searches for two and three runs reject all 19 and 15 eligible ordered length/gain profiles respectively. This proves the upper bound.

## Reproduction and scope

Run from this directory with Lean 4.33.1, the pinned mathlib dependency, Python 3.10+ and a C++17 compiler.

```sh
lake exe cache get
sh reproduce.sh
python3 -B compare_visits.py
```

* [Lean](MO508858.lean) checks the real-parameter witness, the deduction of `run_bound` from the bridge property, the forced equality and disjointness in `tight_cover`, and the arithmetic in `price_step` and `budget`.
* [Python](grid_visits.py) performs both finite checks using determinants, retaining one initial arc per orbit under the 48 signed coordinate permutations about the cube center. It restores all orientations for every run after the first. One global symmetry always suffices to put the first arc in representative form.
* [C++](independent.cpp) independently generates primitive lattice directions, enumerates rational joints and explores all starting orientations. Each coordinate difference has magnitude at most two, so Cramer’s rule bounds both numerator and denominator of the extension parameters by eight. For pruning, every prefix of length $j$ of a tight run must cover at least $2j$ points by the run bound on its suffix.
* [Comparison](compare_visits.py) runs both searches. They give 1,680 disjoint and 17,354 shared transitions. The second explores 9,587,454 prefixes. All 15,534 distinct triples of length, gain and point mask for cost at most two match exactly. Both rule out a single tight run of cost at most four and length 13.

The upper bound is computer-assisted. The finite searches are separate from Lean kernel replay.

## Source comparison

Ripà posed the optimization and supplied the 30-visit construction. His [2025 exactly-once paper](https://optimization-online.org/wp-content/uploads/2025/09/Visiting-exactly-once-all-the-vertices.pdf) studies a different constraint. On 28 December 2026, checking the live question, comments and answers, the cited works, the 27-dot problem, searches for maximum visits and repeated nodes, GitHub, Left to Solve, Crossref and DataCite revealed no earlier proof of this upper bound. Independent review and historical priority remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the upper bound, generated the displayed witness and wrote the Lean and exhaustive checks.
