# The divisor-delay recurrence has subexponential growth

Ctibor O. Zizka’s [A320357](https://oeis.org/A320357) starts with $a(0)=a(1)=1$. For $n\ge2$ it satisfies

$$a(n)=a(n-1)+a(n-\tau(n)),$$

where $\tau(n)$ counts the positive divisors of $n$. On October 15, 2018, Zizka reported the empirical fit $a(n)\sim3.179662855437e^{0.3175n}$ ([source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A320/A320357.seq)).

**For every $s>0$, $a(n)/e^{sn}\to0$.** In particular the ratio to the proposed fit tends to zero. Changing the positive rate or the positive prefactor cannot repair the asymptotic equivalence.

## When are the delays short?

Fix $k$ and write $B_k(N)$ for the number of $1\le j\le N$ with $\tau(j)<k$. We give a finite version of the [classical second-moment argument](https://cs.nyu.edu/~spencer/rg06/prime.pdf) for the number of distinct prime factors.

For a finite set $S$ of primes put $H=\sum_{p\in S}1/p$ and $f(j)=\#\{p\in S:p\mid j\}$. Counting multiples gives

$$
\sum_{j=1}^N f(j)\ge NH-|S|,\qquad
\sum_{j=1}^N f(j)^2\le NH^2+NH.
$$

Indeed, each pair of distinct primes contributes at most $N/(pq)$ to the second sum, while the diagonal contributes at most $NH$. Consequently

$$\sum_{j=1}^N(f(j)-H)^2\le NH+2H|S|.$$

Choose $H>2k$. Each of the $B_k(N)$ exceptional indices contributes at least $H^2/4$ since $f(j)\le\tau(j)$. Thus $B_k(N)\le4N/H+8|S|/H$. Divergence of the prime reciprocal sum lets us make $4/H$ arbitrarily small with $S$ then fixed. This proves $B_k(N)=o(N)$.

## Charging only the exceptional indices

For any $r>0$ choose $k$ so large that $e^{-r}+e^{-rk}\le1$. Induction gives

$$a(n)\le\exp(rn+B_k(n)).$$

When $\tau(n)\ge k$, the two earlier terms use at most fractions $e^{-r}$ and $e^{-rk}$ of the bound. Otherwise $B_k$ rises by one at $n$, so each earlier term uses at most $e^{-1}$ of it. The starting values satisfy the inequality as well.

Take $r=s/4$. The preceding estimate supplies a constant $b$ with $B_k(n)\le rn+b$ for all $n$. Thus $0\le a(n)e^{-sn}\le e^b e^{-sn/2}\to0$.

## Verification

From this directory, with the pinned Lean and Mathlib versions, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_delay.py
```

[The Lean module](A320357.lean) defines the sequence by strong recursion and counts divisors with Mathlib’s `Nat.divisors`. `DivisorDelay.initial` and `step` verify the source equations. `rare` gives the affine bound with arbitrary positive slope. `subexponential`, `proposed_ratio` and `refutation` prove the limits and exclude a limiting ratio of one. The replay prints the standard axiom dependencies and invokes `leanchecker`.

The independent divisor sieve matched all 9,001 terms in [Vaclav Kotesovec’s table](https://oeis.org/A320357/b320357.txt) when run with its downloaded path as argument. For orientation, $\log(a(n))/n$ falls from about 0.3204 at 100 to 0.2543 at 9,000. These computations illustrate the discrepancy. The proof is uniform in $n$.

## Attribution and scope

Zizka gave the recurrence and the empirical rate. Kotesovec supplied the data and elementary ratio bounds. The sparsity argument is a standard idea from Turán’s proof of the Hardy–Ramanujan theorem. The application here controls the recurrence by charging one unit of exponent per short delay. Searches through December 28, 2026 by identifier, constants and recurrence in web results, GitHub and DOI metadata found no earlier proof of this growth result. Historical priority remains open to correction.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the recurrence argument, Lean formalization, checks and exposition. Independent mathematical review is pending.

The original [pull request #189](https://github.com/sarveshkapre/discoveries/pull/189) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
