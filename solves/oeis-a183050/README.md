# Summing knight distances along a diagonal

Let $d(x,y)$ be the minimum knight distance from the origin to $(x,y)$ on the infinite board. Clark Kimberling’s [A183050](https://oeis.org/A183050) (December 22, 2010) asks for

$$T_n=\sum_{j=0}^{n-1}d(n-j,j).$$

This diagonal includes $(n,0)$ and excludes $(0,n)$. At $n=0$ the sum is empty. Colin Barker’s [May 4, 2014 formula](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A183/A183050.seq) holds with the following normalization.

$$
\sum_{n\ge0}T_n z^n=\frac{P(z)}{(1-z^3)^2(1+z^2)(1-z)}
$$

$$
P(z)=3z+z^2+4z^3+4z^5+z^7+z^8-2z^9+4z^{10}-2z^{11}+2z^{12}-2z^{13}.
$$

Four rotations of this half-open diagonal partition $|x|+|y|=n$ for $n>0$. The origin costs zero. Thus [A183052](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A183/A183052.seq) has four times this series, and summing over shells gives another factor $1/(1-z)$ for [A183053](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A183/A183053.seq). These three forms express a single result.

## Where the middle point comes from

For $x\ge y\ge0$, take the maximum of $\lceil x/2\rceil$ and $\lceil(x+y)/3\rceil$, rounded up to match the parity of $x+y$. The exceptions are $(1,0)$ and $(2,2)$ with distances 3 and 4. See [David K’s 2019 answer](https://math.stackexchange.com/questions/3270282/chess-board-knight-distance) for this known formula. The [Lean proof](A183050.lean) checks it against legal walks. In particular, translating by $(2,1)$ adds one to the distance for $x\ge y$ and $x\ge3$.

Let $A_n=d(n,0)$ and $C_n=d(\lfloor n/2\rfloor,\lceil n/2\rceil)$. For $n\ge5$ temporarily include both endpoints of the old diagonal. Shift its points by $(2,1)$ when $x\ge y$ and by $(1,2)$ otherwise. Each of the $n+1$ costs rises by one. The new second coordinates are

$$1,\ldots,\lfloor n/2\rfloor+1\qquad\text{and}\qquad\lfloor n/2\rfloor+3,\ldots,n+2.$$

In the new half-open diagonal only the axis point and one central point remain. Their contributions give

$$T_{n+3}-T_n=A_n+A_{n+3}+n+1+C_{n+3}.$$

The pointwise formula gives $C_{n+3}=C_n+1$ and $A_{n+4}=A_n+2$. Subtracting again at spacing three yields

$$U_n=T_{n+6}-2T_{n+3}+T_n=4+A_{n+6}-A_n.$$

Consequently $U_n+U_{n+2}=14$. This explains the factor $1+z^2$. Taking one final difference annihilates the constant from degree 14 onward. Kernel evaluation of degrees 0 through 13 gives the numerator above.

## Replay and provenance

From this directory with the pinned Lean and Mathlib versions, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_diamond.py
```

The replay checks `KnightDiagonal.shortest`, `diagonal_gf`, `four_sides`, `perimeter_gf` and `diamond_gf`, reports their axiom dependencies and runs `leanchecker`. The independent breadth-first search uses no distance formula or board cutoff. It checks the three series through radius 150 on 45,301 destinations.

The walk model, metric proof, series difference helper and search routine reuse the [square package in PR #185](https://github.com/sarveshkapre/discoveries/pull/185) ([source pin](https://github.com/sunidhiashtekar/sarveshkapre-discoveries/blob/97cc44ab47fca8338907ae8dbd671d26086943c1/solves/oeis-a183047/A183047.lean)). This package is self-contained. The diagonal requires a different recurrence because the shift changes direction across its midpoint.

Kimberling defined the sequences and Barker recorded the empirical functions. Searches through December 28, 2026 by all three identifiers, author and diagonal sum across the web, GitHub, Crossref and a same-day DataCite index of OEIS titles found no earlier proof. The live DataCite query timed out. Historical priority remains open to correction.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed and formalized the summation proof, ran the checks and wrote the exposition. Independent mathematical review is pending.

The original [pull request #186](https://github.com/sarveshkapre/discoveries/pull/186) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
