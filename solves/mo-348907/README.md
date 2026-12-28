# A bijection for Sulanke’s generalized Narayana recurrence

[Tri asked on MathOverflow](https://mathoverflow.net/questions/348907) on 22 December 2019 for a bijective proof of [Sulanke’s Proposition 9](https://doi.org/10.37236/1807), at least when $d=2$ or $3$. Here is a construction for all $d,n\ge2$. Sulanke proved the numerical identity in 2004. The contribution here is the map. It uses a finite matching and can be expensive to construct.

Let $P_{n,k}$ be the chamber words on $1,\ldots,d$, each letter used $n$ times, with $k$ adjacent strict ascents. In each prefix the counts of the letters are weakly increasing in letter order. Write $\mathcal S(u,v)$ for the $v$-subsets of a $u$-set and $D=(d-1)(n-1)$. The two types of objects are

$$
L_k=P_{n,k}\times\mathcal S(n+d-1,d)
$$

and

$$
R_k=\bigsqcup_{0\le h\le\min(d,k)}
 P_{n-1,k-h}\times\mathcal S(D-k+h,h)
 \times\mathcal S(n+k+d-h-1,d-h).
$$

For $0\le k\le D$ the desired bijection $L_k\leftrightarrow R_k$ gives precisely the stated recurrence on taking sizes. Empty path sets contribute nothing.

## 1. Allow slack and label the edges

Let $S_t$ be the weak compositions of $t$ into $dn+1$ parts. In particular $S_0$ contains a single object. For each $M$ construct a bipartite multigraph between

$$
\bigsqcup_{k=0}^M L_k\times S_{M-k}
\quad\text{and}\quad
\bigsqcup_{k=0}^M R_k\times S_{M-k}.
$$

Each edge is a content filling of a rectangle with $d$ rows, $n$ columns and upper bound $b=M+d$. We use [Krattenthaler’s Algorithm HC, section 2](https://arxiv.org/abs/math/9807068). Its inputs are independent integers $1+i-j\le C_{ij}\le b$ in one-based coordinates. The algorithm bijects them to a semistandard tableau $T$ on $[b]$ and independent hook entries $j-n\le H_{ij}\le d-i$. Rows of $T$ are weakly increasing and columns strictly increasing.

A tableau of width $w$ corresponds to a path with $w$ copies per letter and a list of $dw+1$ gaps. Subtract the row index from each entry, leaving weakly increasing rows and columns in $[0,M]$. Sort the cells by this level, then row, then column, all ascending. Record letter $d+1-i$ for row $i$. The order is an extension of the rectangular cell order, which gives precisely the chamber condition. Ties never give a strict ascent. Record the initial level, consecutive level differences less one at each ascent, and the final distance to $M$. These gaps sum to $M$ minus the number of ascents. Conversely recover levels by restoring the compulsory rises, and fill successive occurrences in their rows from left to right. Weak increase in both directions and the tie order are automatic.

We use one further convention. A sequence of choices from sets of sizes $u,u-1,\ldots,u-d+1$ specifies a $d$-subset and a permutation. Draw the indicated elements without replacement in the current sorted order. Keep the chosen subset and the relative order of its draws.

**Left endpoint.** Apply HC to $C$. Use the first column of $H$ as these choices with $u=n+d-1$. Use $T$ for the path and gaps. The unused data are the permutation and the remaining hook columns. Their ranges are exactly a hook filling of width $n-1$.

**Right endpoint before moving stars.** Apply HC to the first $n-1$ columns of $C$, whose input intervals are unchanged. The last content column supplies choices with $u=M+n+d-1$. We get a path with $n-1$ copies and $j$ ascents, gaps totaling $M-j$, and a $d$-subset of $[M+n+d-1]$. The auxiliary data are again a permutation and the hooks of width $n-1$.

## 2. Move a star out of each marked special bin

This step converts the right endpoint to the requisite $R_k$ and the same kind of gaps as on the left. Regard the gaps as stars in $r+1$ bins, with $r=d(n-1)$. Make the first $c=n+j$ bins ordinary. The remaining $r+1-c=D-j$ are special. There are enough bins. An ascent can end only at a letter other than 1, and never at the first occurrence of that letter since no smaller letter can yet have appeared. Thus $j\le(d-1)(n-2)$.

The subset from the last column is a multiset of $d$ marks on $M+n$ sites by subtracting $0,1,\ldots,d-1$ from its increasing list. Give every ordinary bin a site at the start and every star a site just after it. This gives exactly $c+M-j=M+n$ sites. Use bin order and then left-to-right order. Marks at the same site are consecutive.

In a special bin with marks, the first symbol must be a star. Remove that first star. Record the set of the $h$ affected special bins. The new index is $k=j+h$, and the recorded set belongs to $\mathcal S(D-k+h,h)$.

Reserve one mark in each of these $h$ bins. The counts of the remaining $d-h$ marks in the $c+h$ ordinary or affected bins form a weak composition. Encode it as a multiset and add $0,1,\ldots,d-h-1$ in order to get a subset in

$$
\mathcal S(c+d-1,d-h)=\mathcal S(n+k+d-h-1,d-h).
$$

All mark positions are retained by treating marks as extra dividers. The $r+1$ old bins and $d$ dividers give $dn+1$ star runs, now with $M-k$ stars. Keep all zero runs.

**Inverse.** The two subsets recover the affected bins and the exact number of marks in each bin, including the reserved marks. Cut the run list into groups of one more than each mark count and put marks between successive runs of a group. Restore a leading star to each affected special bin. Special bins now have no initial mark. Reading marks by site recovers the multiset, hence the original subset. This recovers all input data.

## 3. Remove labels, then slack

For every vertex on either side, the incident edges correspond bijectively to the same nonempty label set, a permutation of $d$ elements and a hook filling of the smaller rectangle. The inverse HC algorithm and the preceding inverses recover the edge for each label. Both degrees are therefore the same positive integer $q$. Every group of $s$ left vertices has at least $s$ neighbors since its $qs$ edges terminate at vertices each of degree $q$. The sides have equal size by counting all edges. Hall’s theorem gives a perfect matching. Fix one, for example by augmenting paths in lexicographic tie order. Call the resulting augmented bijection $F_M$. This step only pairs vertices connected by an actual filling.

Induct on $M$. Starting at $x\in L_M$ with zero slack, follow $F_M$. If the output has zero slack, return its $R_M$ object. Otherwise it is a lower $R_k$ object with its slack vector. Use the already constructed **inverse** at level $k$ to go back to a lower $L_k$ object with that very same vector. Follow $F_M$ again.

The finite alternating graph has at most one predecessor and successor at each vertex. A starting vertex has no predecessor, so this walk cannot enter a cycle. It ends at zero slack on the right. The reversed walk uses the lower forward maps and recovers the input. At $M=0$ no splicing is needed. This is the desired bijection without using Sulanke’s numerical recurrence.

## Evidence and limits

In this directory, using the pinned Lean toolchain and Python 3.10 or later, run

```sh
lake exe cache get
sh reproduce.sh
python3 bijection.py
```

[MO348907.lean](MO348907.lean) proves the Hall step (`matched`), recursive label and slack cancellation (`extract`), the invertible star deletion (`shift`) and the count of residual marks (`distribute`). `pathBijection` specializes cancellation to the actual chamber path and subset types **given the augmented equivalences**. The HC theorem, tableau conversion and assembly of these inputs are justified above. The Lean file alone does not implement that assembly.

[bijection.py](bijection.py) constructs the multigraph from content fillings, verifies both label systems, finds matchings, splices the maps and checks them against independent generation of both decorated path sets. It checks all $k$ for $(d,n)=(2,2),(2,3),(3,2)$ and $k=0,1$ for $(4,2),(3,3)$. The output lists the sizes of the constructed maps. The finite runs test the construction, with the general proof above.

On 28 December 2026, searches for the question number, Sulanke’s Proposition 9, generalized Narayana recurrences, bijections and rectangular tableaux found related ascent symmetries and the published algebraic proof. [Left to Solve’s formal target](https://lefttosolve.com/p/mo-348907) checks numbers only at $d=2,\ 2\le n\le5$ and $d=3,\ n=2$. No earlier bijection for this recurrence was found. This is a search finding, not proof of priority.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the construction, formalization and checks using the cited published algorithm. Independent review pending.
