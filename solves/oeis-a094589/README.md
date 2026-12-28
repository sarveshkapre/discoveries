# The first correction to the growth of Quet’s sequence

Leroy Quet’s [A094589](https://oeis.org/A094589) (June 7, 2004) starts at $a(1)=1$. For $n\ge1$, add to $a(n)$ the largest sequence value at most $n$. Call this increment $g(n)$.

Bill McEachen proposed quadratic growth with a deficit of order at most $n^{3/2}$ in the [October 6, 2026 formula](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A094/A094589.seq). An earlier [answer by achille hui](https://math.stackexchange.com/questions/2394482/asymptotics-for-the-sequence-a094589) on August 17, 2017 predicted a specific coefficient by a differential approximation. The following bound proves both the growth estimate and that coefficient. For every $n\ge1$,

$$
\left|\frac{n^2}{2}-a(n)-\frac{n\sqrt{2n}}{3}\right|\le 75n^{5/4}.
$$

In particular $(n^2/2-a(n))/n^{3/2}\to\sqrt{2}/3$. The finer approximation and oscillation discussed in the same answer are outside this claim.

## A square at every change of increment

Write $D(n)=n^2-2a(n)$. The sequence grows strictly and $a(n)\ge n$, so the largest index $p$ with $a(p)\le n$ exists and is at most $n$. On the interval from $a(p)$ up to but excluding $a(p+1)$, every increment equals $a(p)$. This gives the exact identity

$$D(a(p)+j)=D(a(p))+j^2,\qquad 0\le j\le g(p).$$

The endpoint is included because the last increment used is still on the same interval. In particular $D(a(1))=-1$ and $D(a(p+1))-D(a(p))=g(p)^2$.

## Bounding the accumulated error

From $n<a(p+1)=g(n)+g(p)$ we have $0\le n-g(n)<p\le g(n)$. Consequently $g(n)>n/2$. Induction gives $8a(n)\ge n^2$, hence $p^2\le8n$ and $n-g(n)\le3\sqrt n$.

Now $D(n+1)-D(n)=1+2(n-g(n))$, so $-1\le D(n)\le7n\sqrt n$. This already gives McEachen’s order estimate. For the coefficient, compare the jump $3g(p)^2$ to $(p+1)^3-p^3$. Their difference in absolute value is at most $3p+1+18p\sqrt p$ because $p^2-g(p)^2\le6p\sqrt p$. Induction from $p=1$ gives

$$|p^3-3D(a(p))|\le12p^2\sqrt p.$$

Write $n=a(p)+j$ with $0\le j<p$. The square identity gives $|3D(n)-p^3|\le15p^2\sqrt p$, and $p^2-2n=D(p)-2j$ gives $|p^2-2n|\le7p\sqrt p$.

For $q=\sqrt{2n}$ use $|p^3-q^3|\le |p^2-q^2|(p+q)$. As $p\le3\sqrt n$ and $\sqrt p\le2n^{1/4}$, this last error is at most $210n^{5/4}$. The other error $15p^2\sqrt p$ is at most $240n^{5/4}$ using $p^2\le8n$. Adding and dividing by six proves the stated inequality.

## Replay and scope

[The Lean file](A094589.lean) defines the sequence by strong recursion. `Quet.one`, `step` and `greatest` identify the initial condition and exact increment among all positive-index terms. `within` proves the square identity. `growth`, `expansion`, `leading` and `correction` give the estimates and the two limits.

From this directory with the pinned toolchain and Mathlib, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_growth.py
```

The replay prints standard axiom dependencies and runs `leanchecker`. The Python check uses binary search on the generated prefix and integer square-root enclosures through $n=100000$. Supplying [Michael De Vlieger’s table](https://oeis.org/A094589/b094589.txt) as its sole argument matched all 10,000 published values.

[A250983](https://oeis.org/A250983) describes the runs of the increments. The 2017 discussion records numerical fits and a heuristic. Searches through December 28, 2026 using both identifiers, the rule, authors and asymptotic terms across web results, GitHub and DOI metadata found no earlier proof of this estimate. Historical priority remains open to correction.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the discrete estimates, Lean proof, checks and exposition. Independent mathematical review is pending.

The original [pull request #187](https://github.com/sarveshkapre/discoveries/pull/187) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
