# A primorial digit sum can increase after taking the gcd

[Antti Karttunen’s A374034](https://oeis.org/A374034) (27 June 2024,
[revision 8](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A374/A374034.seq))
records an apparent inequality for every positive integer. It fails at
**14,288,400**, where the two sides are **8 and 4**.

## Statement and calculation

Write $p\#$ for the product of primes up to and including $p$ and put
$w_p = (p-1)\#$ for primes $p$. Let $s(m)$ be the digit sum with successive
radices $2,3,5,7,\ldots$, equivalently the fewest primorials (including 1,
with repetition) that sum to $m$ ([A276150](https://oeis.org/A276150)).
For $n=\prod p^{e_p}$ use the [additive log](https://oeis.org/A276085)
and [derivative](https://oeis.org/A328768)

$$
L(n)=\sum_{p\mid n}e_p w_p,\qquad
D(n)=\sum_{p\mid n}e_p w_p\cdot(n/p).
$$

The proposed inequality is
$s(\gcd(L(n),D(n)))\le s(D(n))$ for $n\ge1$. The right side is
[A328771](https://oeis.org/A328771).

At $n=2^4 3^6 5^2 7^2=14\,288\,400$ the contributions are

| $p$ | $w_p$ | $e_p w_p$ | $e_p w_p\cdot(n/p)$ |
|---:|---:|---:|---:|
| 2 | 1 | 4 | 28,576,800 |
| 3 | 2 | 12 | 57,153,600 |
| 5 | 6 | 12 | 34,292,160 |
| 7 | 30 | 60 | 122,472,000 |
| **Total** | | **88** | **242,494,560** |

The derivative is $88\cdot 2\,755\,620$, so the gcd is 88. The
expansions are

$$
\begin{aligned}
88 &= 2\cdot2+4\cdot6+2\cdot30,\\
242\,494\,560 &= 2\,310+2\cdot9\,699\,690+223\,092\,870.
\end{aligned}
$$

All coefficients lie below the next radix. Thus the digit sums are 8
and 4. Carrying $p$ copies of $w_p$ to one copy of $p\#$ always decreases
the summand count, and successive divisions with remainder give a unique
carried expansion. This also proves minimality.

### A short certificate for the lower bounds

Lean checks minimality directly. For $0\le m<29\#$ set

$$
S(m)=\sum_{p\le23,\ p\ \mathrm{prime}}(p-1)\left\lfloor m/(p\#)\right\rfloor .
$$

This is superadditive by the floor inequality. For any primorial $c<29\#$,
$S(c)=c-1$ by telescoping the differences $c/w_p-c/(p\#)$ for
$p\#\le c$. Hence any sum of $k$ primorials with total $m$ satisfies
$m\le S(m)+k$. The two displayed expansions attain that lower bound.
The formal proof checks the single-coin identity on the 29 possible
indices below 29, with repeated place values harmless.

## Verification

From this directory with the pinned Lean 4.33.1 toolchain and Python 3

```sh
lake exe cache get
sh reproduce.sh
python3 check_primorial.py
```

- `PrimorialComparison.values` computes both functions from the prime
  factorization. `digit_sums` proves both minima over lists of arbitrary
  length. `counterexample` negates the universal inequality. The replay
  prints the axiom sets and checks the module with `leanchecker`.
- The Python script enumerates products of 2, 3, 5 and 7 through 20 million,
  using $D(np)=pD(n)+nw_p$ and ordinary mixed-radix division. It rediscovers
  the witness independently. No claim of global minimality is made.

## Sources and credit

Karttunen proposed the comparison and supplied the original data. The
[PARI code](https://github.com/gfis/OEIS-prog/blob/fb375daf77829667fb7d46a43f3856dbfc5e8702/prog/gp/a374/A374034.gp)
and [jOEIS implementation](https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a374/A374034.java)
evaluate terms. Searches on 28 December 2026 by sequence numbers, the
primorial derivative comparison and the witness values found no prior
resolution. Independent review remains open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
counterexample, proof, formalization and checks.
