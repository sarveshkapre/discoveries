# A recurrence for words with a strict middle gap

R. H. Hardin posed [A250387](https://oeis.org/A250387) on 20 November 2014. A word has length $n+3$, with letters from $0$ through $k$. In every consecutive four letters, the maximum of one pair must differ from the minimum of the complementary pair, for all six choices of first pair. Equivalently, the second and third letters in sorted order differ. See the [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A250/A250387.seq).

**Result.** For every $k\ge1$ the column has a monic integer recurrence of order $7k-4$ with nonzero last coefficient, starting at $n=1$. The construction below gives its polynomial. The shortest order may be smaller. For instance $k=1$ gives the constant 6. For every fixed $n\ge1$ the row is a polynomial in $k$ of degree exactly $n+3$.

## Why a linear number of coordinates works

Let $W(a,b,c)$ count legal continuations by $n$ letters after a fixed triple. Complementing all letters preserves legality. With $x<y$, a triple $(a,x,y)$ of distinct letters forbids exactly one next letter, its median. For $a=x$ the new letter must exceed $x$. For $a=y$ it must be below $y$. This description suggests separating suffixes according to where $a$ lies.

Here is a representation of the whole table. The four lists $p,q,s,Q$ have indices $1,\ldots,k-1$, and take value zero outside this range. The lists $t,A$ run from 1 to $k$ and $P$ from 0 to $k-1$. Put

$$
H_u(x)=\sum_{d=x+1}^k u(d),\qquad
B_u(x)=\sum_{d=1}^x u(k-d),\qquad
r(x)=(k-x)P(x)+H_Q(x).
$$

For $x<y$ read the count as follows.

| Condition | $W(a,x,y)$ |
|---|---|
| $a<x$ | $s(x)+t(y)$ |
| $a=x$ | $t(y)-xP(k-y)-B_Q(x)$ |
| $x<a<y$ | $p(x)+t(y)-Q(k-a)$ |
| $a=y$ | $p(x)+r(k-y)$ |
| $a>y$ | $p(x)+q(y)$ |

For $a<y$ let $W(a,y,y)=A(y)$. An all-equal triple has zero count. Complementation gives the other cases. For $n=1$ use $p=s=Q=0$, $q=t=k$ on their respective domains, $P=1$ and $A(y)=y$. These values give the allowed number of fourth letters in each case.

## The update

Define three functions on the old coordinates.

$$
\begin{aligned}
f(x)&=r(x)-xQ(x)+H_t(k-x)-B_q(x),\\
g(y)&=y p(k-y)+B_q(y-1)+(k-y)s(y)+H_t(y),\\
h(x)&=\sum_{y>x}\big(t(y)-xP(k-y)-B_Q(x)\big).
\end{aligned}
$$

To see why they occur, fix $x<y$ and sum $W(x,y,d)$ over possible $d$. Reflection and the preceding table give the following five contributions.

| New letter | Contribution |
|---|---|
| $d<x$ | $x(p(k-y)-Q(x))+H_t(k-x)$ |
| $d=x$ | $p(k-y)+r(x)$ |
| $x<d<y$ | $(y-1-x)p(k-y)+B_q(y-1)-B_q(x)$ |
| $d=y$ | $A(y)$ |
| $d>y$ | $(k-y)s(y)+H_t(y)$ |

Their sum is $f(x)+g(y)+A(y)$. Delete the forbidden median for a distinct triple, or keep the required open interval for a tie. For equal last letters and $a<y$, reflection gives $h(k-y)$. Substitution shows that the same representation works at $n+1$ with these new lists, where $c=r(0)$.

$$
\begin{aligned}
p'(x)&=f(x)-c,& q'(x)&=g(x)+c,\\
s'(x)&=f(x)-r(x),& Q'(x)&=q(x)-c,\\
t'(y)&=g(y)+A(y)-p(k-y),& P'(x)&=p(x)+c,\\
A'(y)&=h(k-y).
\end{aligned}
$$

In particular $f(0)=c$. The shifts by $c$ ensure $p'(0)=0$ and cancel in the table. For example $r'(k-y)=y p(k-y)+B_q(y-1)+c$, so the row $a=y$ gives precisely the sum over $d<y$.

This integer linear map $M$ acts on $4(k-1)+3k=7k-4$ coordinates. Summing $W$ over the initial triples is a linear functional. Cayley–Hamilton therefore gives the recurrence with polynomial $\det(XI-M)$ from the first term.

## Why the final coefficient survives

Suppose all new lists vanish. The equation for $P'(0)$ gives $c=0$. Then $p=q=0$ and $f=r=h=0$ on $0,\ldots,k-1$. For $0<z<k$ the equations $f(z)=h(k-z)=0$ imply

$$
zQ(z)=H_t(k-z)=(k-z)\sum_{i<z} P(i)+z\big(Q(z)+H_Q(z)\big).
$$

Since $r(z)=0$, this reduces to $zP(z)=\sum_{i<z}P(i)$. By induction $P$ is constant. The equation $r(k-1)=0$ gives $P(k-1)=0$, also covering $k=1$. Now $r=0$ kills all tails of $Q$, so $Q=0$. In turn $h=0$ kills all tails of $t$. Finally $q'=0$ forces $s=0$, and $t'=0$ forces $A=0$. Thus $M$ has trivial kernel and its determinant is nonzero.

## Rows

Every admissible word using $d$ symbols has a unique increasing relabeling onto $0,\ldots,d-1$. The six pair comparisons are invariant in both directions. If $L(n,d)$ counts the surjective relabelings, then

$$
T(n,k)=\sum_{d=0}^{n+3} L(n,d)\binom{k+1}{d}.
$$

The increasing permutation contributes to $L(n,n+3)$. The leading coefficient is therefore positive.

## Earlier work and attribution

The formulas for individual alphabets were studied separately. Colin Barker recorded the recurrence and generating function in [A250381](https://oeis.org/A250381) in 2017. Adrian Perez Fontelles proved fixed instances by transfer matrices, including [A250381](https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/10001-10500/10463-PROOF.pdf) and [A250386](https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/07001-07500/07083-PROOF.pdf) dated 8 September 2026. [Quantavane's results](https://github.com/arhancanli/quantavane-oeis-lean/blob/HEAD/RESULTS.tsv) include Lean entries for A250382 through A250386. The claim here concerns a single construction for unbounded $k$. Searches on 28 December 2026 for A250387, the adjacent columns, Hardin's pair condition and the recurrence order found no prior general proof. Independent review is pending.

The support-count argument adapts [the A250140 submission](https://github.com/sarveshkapre/discoveries/pull/242). The four-letter predicate and the transition above are specific to A250387. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.

## Reproduction

Run in this directory with the pinned Lean toolchain and Python 3.8 or later.

```sh
lake exe cache get
sh reproduce.sh
python3 check_gap.py
```

[MiddleGap](A250387.lean) defines the six original comparisons in `gap`. Theorems `update` and `count_eq` connect the smaller map to literal words. Theorems `order`, `hardin` and `binary` prove the column claims. The row expansion and positive top coefficient are `row` and `top_pos`. The script prints the axiom sets and replays the kernel.

[The Python check](check_gap.py) separately counts with sorted quadruples for 720 cases. It calculates characteristic coefficients from traces using Newton identities and compares them with the six [fixed columns](https://oeis.org/A250386) A250381–A250386. At $k=2$ the descending coefficients are $(1,-1,-2,1,-3,1,7,-1,0,0,-1)$. It also tests the first three row formulas at seven points, enough by the degree bound, and regenerates the SHA-256 of all 9,999 [published terms](https://oeis.org/A250387/b250387.txt). For direct file comparison run `python3 check_gap.py /path/to/b250387.txt`. These numerical comparisons are independent of the general Lean proof.
