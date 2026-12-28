# A zero-one polynomial can approach the vertex bound

[Connor, MathOverflow 497337](https://mathoverflow.net/questions/497337)
(7 July 2025) asks whether a uniform positive gap follows from integral
coefficients. Write $r=\sqrt2$ and $q=r-1$. For a family of distinct
sets $\mathcal A\subseteq 2^{[m]}$ put

$$
 f(z)=\sum_{B\in\mathcal A}\prod_{i\in B}z_i,\qquad
 g(z)=r\prod_{i=1}^m(1+qz_i)-q\prod_{i=1}^m(1-z_i).
$$

**No.** For every $c>0$ and all sufficiently large $m$, there is such a
family with $f\ge g$ on $[0,1]^m$ and $f(\mathbf1)<(r+c)r^m$.
Since $g(\mathbf1)=r^{m+1}$ for $m\ge1$, the minimum possible ratio
$f(\mathbf1)/r^m$ tends to $r$. We interpret $c$ as independent of $m$.
The proof does not determine the exact minimum in each dimension.

## From a polynomial to a family

As [te4 observed on 8 July 2025](https://mathoverflow.net/questions/497337#comment1295245_497337),
it suffices to check the vertices. A multilinear polynomial at $z$ equals
its expected value at the indicator of a random set including each $i$
independently with probability $z_i$. At vertex $S$, write
$X_S=|\mathcal A\cap 2^S|$. We need the empty set and
$X_S\ge r^{s+1}$ whenever $s=|S|>0$.

## Pay for all deficient vertices

Let $\delta=\min(c/2,1/4)$, $L=r+\delta$ and $t=\delta/2$. Start with
the empty set. Include each nonempty $B$ independently with probability
$Lq^{|B|}$. These probabilities lie in $[0,1]$ since $L<2$ and $q<1/2$.
For each fixed $S$,

$$
 \mu_S=\mathbb E X_S=L(1+q)^s-(L-1)=Lr^s-(L-1).
$$

Whenever $X_S<r^{s+1}$, add **every** subset of $S$. This works because
$2^s\ge r^{s+1}$ for $s\ge1$. The redundant repair at $S=\varnothing$
does no harm. Duplicates cost nothing in a union.

A charge of $2^s\exp(t(r^{s+1}-X_S))$ covers the cost of repairing $S$.
Independence and $1+x\le e^x$ give
$\mathbb E e^{-tX_S}\le\exp((e^{-t}-1)\mu_S)$.
Put

$$
 b=(1-e^{-t})L-tr,\qquad D=\exp((1-e^{-t})(L-1)).
$$

Here $b>0$ since $e^t\ge1+t$ and $L>(1+t)r$. Thus the expected charge
is at most $D\,2^s e^{-b r^s}$. The sixth Taylor term is enough.
Using $e^x\ge x^6/720$ for $x>0$ and $r^6=8$, this is at most

$$
 C\,4^{-s},\qquad C=720D/b^6.
$$

Summing over all vertices gives an expected total repair cost at most
$C(5/4)^m$. Some repaired family therefore has size at most
$Lr^m+C(5/4)^m$. Since $5/4<r$ and $L<r+c$, this proves the assertion.
The deficient vertices need not be independent. Only the initial choices
of monomials are independent.

## Reproduction

[MO497337.lean](MO497337.lean) implements the probability calculations
as finite weighted sums. `CubeMajorant.interpolate` proves the cube step,
`mean_repaired` the expected cost, `counterexamples` the assertion for
all sufficiently large dimensions and `no_uniform_gap` the literal
negation with threshold 100. All four replay using only `propext`,
`Classical.choice` and `Quot.sound`.

```sh
lake exe cache get
sh reproduce.sh
python3 check_cube.py
```

The Python companion checks every family through dimension four, using
integer squares at the vertices. It also gives conservative sufficient
dimensions for three sample gaps.

| Gap | Failure for every dimension at least |
| --- | ---: |
| 1/10 | 543 |
| 1/100 | 808 |
| 1/1000 | 1072 |

These extra numerical bounds are separate from Lean. Indeed
$b\ge t(\delta-tr)/(1+t)>\delta^2/12$ since $r<3/2$ and $t\le1/8$.
Also $D<e<3$ and $(5/4)/r<25/28$. The script checks when
$2160(12/\delta^2)^6(25/28)^m<\delta$ by rational arithmetic.

## Sources and scope

The question and te4's vertex reduction are credited above. The construction
uses the standard [randomized rounding and alteration method](https://www.csa.iisc.ac.in/~arindamkhan/courses/ApproxAlgo22/handwritten/hand_w4.pdf).
[Ellis and Sudakov](https://arxiv.org/abs/1010.4877) study a related
requirement that every set be represented as a disjoint union. Our count
condition imposes no such representation. On 28 December 2026 the question
had no answer. Searches by title, number, cube inequality, set systems and
generators located no earlier resolution. Historical priority is unconfirmed.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof,
formalization and checks. Independent review pending.
