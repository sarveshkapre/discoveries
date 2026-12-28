# Which end of the ladder does a complete path reach?

Christopher Hunt Gribble's [A213478](https://oeis.org/A213478) (June 12, 2012) and [A214119](https://oeis.org/A214119) (July 4, 2012) count complete induced paths by start and finish on a grid of $n\times2$ vertices, $n\ge2$. Here complete means the **last** tip cannot be extended, following [the source program](https://oeis.org/wiki/Complete_non-self-adjacent_paths%3AProgram). The paths are ordered.

Let $F_0=0,F_1=1$ and put $W(0)=0$, $W(d)=F_{d+2}$ for $d\ge1$. From either vertex in column $k$, numbering from 1 to $n$, exactly $W(k-1)$ paths finish at the left end and $W(n-k)$ at the right. Their sum counts all complete paths from that vertex.

* In the [start table](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A213/A213478.seq), the first column gives $F_{n+1}$. For $1<k<n$ the count is $F_{n-k+2}+F_{k+1}$. The displayed quarter uses $1\le k\le\lceil n/2\rceil$. The formula's cases should be $k=1$ and $k>1$ on this range. The printed positive-index rule at $(2,1)$ gives 3, while the count is 2.
* In the [end table](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A214/A214119.seq), every individual corner receives $F_{n+3}-3$ paths. No path ends in an interior column.

## Proof

Before the first horizontal move there can be at most one vertical move. There has to be a horizontal move since $n\ge2$. A change of horizontal direction would either revisit a vertex immediately or follow a single vertical step and put the new vertex next to the earlier vertex in the previous column. Both are forbidden. A move forward into a new column is always legal until the boundary is reached.

For a chosen direction at distance $d>0$ from the boundary, record the $d+1$ visited columns by a binary word. A one indicates a vertical move. Adjacent ones create a chord of a unit square. Conversely these are the only possible chords, because the path moves monotonically through columns. At the boundary exactly one of the last two bits must be one. With neither bit set one could still cross to the other row.

Choose any word of length $d$ without consecutive ones. Its last bit determines the unique complementary final bit. There are $F_{d+2}$ such words by splitting on an initial zero or an initial one followed by a forced zero, with counts 1 and 2 at lengths 0 and 1. This proves the distribution.

For either specified final row, each relative path lifts to exactly one starting row since each vertical step changes rows. Summing over distances gives $\sum_{d=1}^{n-1}F_{d+2}=F_{n+3}-3$. This also explains why no factor of two enters the end count.

**Refinement by length.** For $1\le p\le d$, the number making $p$ vertical moves is

$$\binom{d+1-p}{p-1}+\binom{d-p}{p-1}.$$

If the last bit is one, choose $p-1$ nonadjacent positions in the first $d-1$ slots. If the penultimate bit is one, only $d-2$ slots remain, with the case $d=1$ giving the two words 01 and 10 directly. Subtracting the successive offsets $0,1,\ldots,p-2$ from the chosen positions gives the binomial counts. The path has $d+p$ edges and changes row parity by $p\bmod 2$.

## Formal verification

[The Lean development](A213478.lean) works from a move search. It keeps the exterior and the closed neighborhoods of all vertices preceding the tip unavailable. A move updates this set and recenters the coordinates. `Ladder.distribution` proves the formula for arbitrary terminal-column weights by induction on the remaining distance. A cross-step blocks crossing in the next column. Both directions are handled by the same lemma.

A path visits at most $2n$ vertices. `walk` uses one unit of search budget per vertex including the terminal test, and the theorem applies for every budget at least $2n$. `Ladder.starts`, `first`, `inside`, `ends` and `no_interior_end` give the two arrays. `index_check` verifies the indexing discrepancy. The length refinement is proved above and checked separately by enumeration.

```sh
lake exe cache get
sh reproduce.sh
python3 check_ladder.py
```

Run in this directory with the pinned Lean 4.33.1 dependencies. Kernel replay passed with only standard axioms. The independent Python check enumerates all ordered paths on both rows through $n=20$ and compares the joint endpoints and number of vertical moves. It agrees with all 71 displayed start values and 109 end values.

Gribble supplied the tables and proposed Fibonacci laws. Searches on December 28, 2026 by identifiers, author, ladder paths and endpoint description across OEIS, GitHub, Left to Solve, publication indexes and web results found no earlier proof of this distribution. The related [A213106](https://oeis.org/A213106) proposes a recurrence for aggregate counts. [PR #226](https://github.com/sarveshkapre/discoveries/pull/226) treats width three via a different column transfer. Independent review pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
