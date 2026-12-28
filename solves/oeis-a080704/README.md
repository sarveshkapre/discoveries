# The limiting slope of Cloitre’s A080704

[Benoit Cloitre, March 1, 2003](https://oeis.org/A080704) asks whether
$a(n)/n$ tends to $62/25$. The actual limit is the unique root $c$ in
$[2.481,2.482]$ of

$$c^3-2c^2-2c+2=0.$$

Moreover $|a(n)-cn|\le160\sqrt n$ for all positive integers $n$.
Numerically $c=2.481194304\ldots$, slightly above $62/25=2.48$.
The constant in the error estimate is convenient and may be improved.

## The original membership rule

Start at $a(1)=2$. For $n>1$, if $n$ is a value of the sequence, set
$a(n)$ to the smallest even integer strictly above $a(n-1)$. Otherwise
add three. Set $a(0)=0$ solely as a sentinel. Checking earlier values
suffices since induction gives $2n+(a(n)\bmod 2)\le a(n)\le3n$.
`EvenHits.original_rule` verifies the minimum against full membership.

## A third iterate

Let $B(n)$ count gaps of size two among the first $n$ steps, including
the step from zero. Every $a(n)$ with $n\ge1$ is a hit, so $a(a(n))$
is even. In the interval of indices from $a(n)+1$ to $a(n+1)$ only the
last index is a hit. Starting at an even value, this gives

| Gap $a(n+1)-a(n)$ | Steps across the interval | Sum | Twos |
| ---: | --- | ---: | ---: |
| 1 | 2 | 2 | 1 |
| 2 | 3, 1 | 4 | 0 |
| 3 | 3, 3, 2 | 8 | 1 |

These are the substitutions recorded by [Matthew Vandermast in A080717](https://oeis.org/A080717)
on March 6, 2003. Summing the two right columns, with $a(1)=2$,
$a(2)=4$, $B(1)=1$ and $B(2)=2$, gives

$$a(a(n))+n+B(n)=3a(n),\qquad B(a(n))+B(n)=n+2.$$

Eliminate $B$ at $n$ and $a(n)$ to get, for $n\ge1$,

$$a(a(a(n)))+2n+2=2a(a(n))+2a(n).$$

## Why the slope exists

The cubic changes sign across the indicated interval. Take any root
$c$ there. Writing $E(m)=a(m)-cm$, the identity gives

$$E(a(a(n)))=(2-c)E(a(n))+(2+2c-c^2)E(n)-2.$$

The coefficients have absolute values at most $1/2$ and $5/6$.
For $m\ge4$, let $n$ be maximal with $a(a(n))\le m$. Gaps in the double
iterate are at most nine, so $0\le m-a(a(n))\le8$. Hence
$|E(m)-E(a(a(n)))|\le24$, since both the increase in $a$ and the
corresponding linear increment lie in $[0,24]$.

Now $a(n)\le m/2$ and $n\le m/4$. The induction bound
$|E(j)|\le160\sqrt j$ for $j<m$ gives

$$|E(m)|\le160\left(\tfrac12\cdot\tfrac34+\tfrac56\cdot\tfrac12\right)
\sqrt m+26\le160\sqrt m.$$

The first four indices follow from the growth bounds. Dividing by $m$
proves convergence. Uniqueness of the limit also gives uniqueness of the
root in the interval.

## Comparison and replay

The [question snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A080/A080704.seq)
already suggests the rational approximation. Vandermast’s gap rule is
prior work and provides a route via substitution theory. The cubic root
is separately tabulated as [A365814](https://oeis.org/A365814) in a graph
context. The contribution here is the exact slope, third-iterate identity
and explicit bound from the original rule. Searches for A080704, A080717,
A365814, Cloitre, the substitution and both decimal slopes across OEIS,
GitHub, the web, Crossref and DataCite on December 28, 2026 located no
earlier determination of this slope for A080704. Independent review and
historical priority remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the
argument, formalized the proof and prepared the checks and exposition.

From this directory with elan and Python 3, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_slope.py
```

In namespace `EvenHits`, Lean 4.33.1 checks `original_rule`, `growth`,
`iterate`, `error_bound`, `slope`, `exact_limit` and `refutation`. The
audit uses only `propext`, `Classical.choice` and `Quot.sound` and
replays the module with `leanchecker`.

The independent program compares membership with 249,999 substituted
gaps, checks 40,610 third iterates and brackets the cubic root between
two consecutive billionths by integer arithmetic. It starts with the
first listed gap 2, corresponding to $S(1)$ in Vandermast’s notation.
All 10,000 published terms agreed. To repeat that comparison download
[Eldar’s table](https://oeis.org/A080704/b080704.txt) and run
`python3 check_slope.py b080704.txt`.

The original [pull request #197](https://github.com/sarveshkapre/discoveries/pull/197) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
