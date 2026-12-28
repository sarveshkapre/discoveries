# When the number of distinct digits equals the number of divisors

Let $a(n)$ enumerate, starting at $n=1$, the positive integers with as many **distinct decimal digits** as positive divisors. For example $13$ qualifies and $11$ does not. Charles R. Greathouse IV conjectured the following asymptotic on 23 February 2017 in Reinhard Zumkeller’s [A132077](https://oeis.org/A132077).

$$
a(n)\sim\frac{n\log n}{P(4)},\qquad
P(4)=\sum_{p\ \mathrm{prime}}p^{-4}.
$$

We prove the prediction. The main term comes from integers that cannot occur in the first 10,000 published terms, since those terms are all below 85,000.

## The finite comparison

Write $A(N)$ for the number of qualifying integers through $N$, and let

$$
B(N)=\sum_{p\le N}\pi(\lfloor N/p^4\rfloor)
$$

where $p$ runs over primes. This counts numbers $p^4q$ for prime $q$, **including** $q=p$. The representation is unique. Otherwise the fourth power of one prime would divide a different prime.

For $N\ge1$ put $k=1+\lfloor\log_{10}N\rfloor$. We claim

$$
|A(N)-B(N)|\le22\cdot9^k.
$$

* If all ten digits occur, qualification means exactly ten divisors. The product formula for the divisor count gives precisely the shapes $p^4q$ with $p\ne q$, and $p^9$.
* A disagreement therefore needs a missing digit, a fifth power or a ninth power. For any one omitted digit, even allowing leading zeros and the empty word gives at most $1+9+\cdots+9^k\le2\cdot9^k$ strings. Take the union over the ten digits.
* Each exceptional power has base below $9^k$, since $N<10^k\le(9^k)^2$. These two families add at most $2\cdot9^k$.

In particular $(A(N)-B(N))\log N/N\to0$ since $N\ge10^{k-1}$.

## Summing and inverting

Use the [prime number theorem](https://dlmf.nist.gov/27.12) in the form $\pi(t)\log(t)/t\to1$. For fixed $p$ put $t=\lfloor N/p^4\rfloor$. Then $t/N\to p^{-4}$ and $\log t/\log N\to1$, hence $\pi(t)\log N/N\to p^{-4}$.

Passing the limit through the sum needs a uniform bound. Take $c\ge0$ such that $\pi(t)\log t\le ct$ for all positive integers. The summand is zero at $t=0$. Otherwise $N< p^4(t+1)\le 2p^4t$, so

$$
\pi(t)\log N\le ct+2t(4p+2)\le(c+12)pt.
$$

Divide by $N\ge p^4t$. The resulting bound $(c+12)/p^3$ is summable. Dominated convergence gives $B(N)\log N/N\to P(4)$, and the finite comparison gives the same limit for $A$.

This positive limit implies infinitude. With $m=a(n)$ we have $A(m)=n$, so $u=n\log m/m\to P(4)$. Now

$$
\frac{\log n}{\log m}
=1+\frac{\log u-\log\log m}{\log m}\longrightarrow1.
$$

Multiplying by $u$ and taking reciprocals proves the claim.

## What was known

[The pinned entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A132/A132077.seq) credits Greathouse with the conjecture and the predicted dominant family. On the same day he gave the asymptotic for [A178739](https://oeis.org/A178739), the distinct-prime products alone. The classification by ten divisors is recorded in [A030628](https://oeis.org/A030628), which also includes 1 by convention. The constant is [A085964](https://oeis.org/A085964).

The claim here concerns the digit condition. We give a quantitative comparison and derive the asymptotic directly from the prime number theorem. Searches on 28 December 2026 for both identifiers, the digit and divisor conditions, the prime signature and the proposed constant included OEIS, GitHub, Left to Solve, Crossref, DataCite and web searches. No earlier proof for the digit condition was located. Historical priority and independent review remain open.

## Reproduction

In this directory with Lean 4.33.1 and the pinned mathlib dependency, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_digits.py
```

[The formalization](A132077.lean) proves `transfer` unconditionally. The only external theorem supplied **as a hypothesis** to `pair_limit`, `count_limit`, `index` and `asymptotic` is the classical prime number theorem in the form displayed above. The Lean package checks the entire deduction from that theorem and does not reprove it. The axiom audit and kernel replay are in `reproduce.sh`.

The independent divisor sieve checks all 10,000 rows of [Zumkeller’s table](https://oeis.org/A132077/b132077.txt) by digest and the prime-pair decomposition through 250,000. It also finds 75 products $31^4q$ with $q\le250000$ prime, $q\ne31$, containing every digit. For instance $19\,858\,472\,063$ qualifies. The proof uses no finite sample.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
