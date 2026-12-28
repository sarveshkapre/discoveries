# Knight distances over a square and its boundary

On the infinite chessboard, let $d(x,y)$ be the fewest knight moves from the origin to $(x,y)$. Clark Kimberling’s [A183047](https://oeis.org/A183047) sums $d$ over $[-n,n]^2$ and [A183048](https://oeis.org/A183048) sums it over the boundary. Paths may leave the square. Denote the sums by $S_n$ and $B_n$, with $S_0=B_0=0$.

Colin Barker proposed both generating functions on May 4, 2014 ([square snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A183/A183047.seq), [boundary snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A183/A183048.seq)). They are equivalent since $B_n=S_n-S_{n-1}$ for $n>0$. With the denominator normalized to have constant term one, the two answers are

$$
\sum_{n\ge0}B_n z^n=\frac{P(z)}{(1-z^2)^2(1-z^3)},\qquad
\sum_{n\ge0}S_n z^n=\frac{P(z)}{(1-z)(1-z^2)^2(1-z^3)}
$$

where $P(z)=20z+32z^2+20z^3+4z^4+8z^5+20z^6+16z^7-8z^8-8z^9$.

## Translating one side

By symmetry take $x\ge y\ge0$. Set $m=\max(\lceil x/2\rceil,\lceil(x+y)/3\rceil)$. The distance is $m$ rounded up to the parity of $x+y$, except at $(1,0)$ and $(2,2)$ where it is 3 and 4 respectively. This pointwise formula is known. See [David K’s answer of July 1, 2019](https://math.stackexchange.com/questions/3270282/chess-board-knight-distance) and Kimberling’s case recurrence in [A065775](https://oeis.org/A065775).

The [Lean proof](A183047.lean) derives this metric from legal walks. Coordinate changes, total displacement and checkerboard parity give the lower bound. One and two moves cannot reach the respective exceptions. For attainability, from a nonzero point in the indicated octant subtract $(2,1)$ and use symmetry. The distance falls by one except at $(1,1),(2,0),(3,1),(4,3)$, where the proof gives alternate predecessors.

For $n\ge3$ and $0\le j\le n$ both terms inside the maximum increase by one under $(n,j)\mapsto(n+2,j+1)$. Parity also changes. Hence

$$d(n+2,j+1)=d(n,j)+1.$$

Write $F_n=\sum_{j=0}^n d(n,j)$ and $E_n=d(n,0)+d(n,n)$. Reflections give $B_n=4(2F_n-E_n)$, with axes and corners counted just once per quadrant. The translated points fill the next half-side except its two ends. Thus

$$F_{n+2}=F_n+n+1+E_{n+2}.$$

Taking differences twice gives

$$B_{n+4}-2B_{n+2}+B_n=4(4+E_{n+4}-E_n).$$

The axis distance increases by two every four indices and the diagonal distance increases by two every three. The right side therefore has period three. Multiplying the boundary series by $(1-z^2)^2(1-z^3)$ kills every coefficient from degree 10 onward. The first ten boundary sums are $0,20,32,60,88,140,184,260,312,412$, giving $P$. One extra summation yields the square series.

## Verification and attribution

Run from this directory using the pinned Lean and Mathlib versions.

```sh
lake exe cache get
sh reproduce.sh
python3 check_board.py
```

`KnightSquare.shortest` proves minimality and constructs a walk. `recurrence` checks the period-three difference identity. `boundary_gf` and `square_gf` are formal power series equalities over the integers after clearing denominators. The replay reports standard axiom dependencies and runs `leanchecker`. An independent breadth-first search verified both series through radius 120 on 58,081 target squares. Its search frontier is unrestricted.

Kimberling introduced the sequences in December 2010. Barker supplied the two empirical formulas. Searches through December 28, 2026 for both identifiers, initial values and equivalent distance sums in web results, GitHub and DOI metadata found prior work on individual distances but no earlier proof of these two equivalent series. Historical priority remains open to correction.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the summation argument, formalized the metric and generating functions, ran the checks and prepared the exposition. Independent mathematical review is pending.

The original [pull request #185](https://github.com/sarveshkapre/discoveries/pull/185) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
