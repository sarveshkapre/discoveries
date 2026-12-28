# A strict doubling bound for factorial abundancy thresholds

Let $a(n)$ be the least positive $k$ such that the sum of the positive divisors of $k!$ is at least $n\,k!$. Then

$$a(n+1)<2a(n) \qquad(n\ge 2).$$

This proves the first observation made by Benoit Cloitre on August 18, 2002 in [Labos Elemer’s A061556](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A061/A061556.seq). The lower endpoint matters. We have $a(1)=1$, $a(2)=3$, $a(3)=5$, and $a(4)=9$. The strict margin is only one at $n=2,3$.

## A uniform gain on an interval just short of doubling

Write $F(k)=\sigma(k!)/k!$ and $M(k)=\prod_{p\le k}p/(p-1)$ over primes. The reciprocal-divisor sum $F(k)=\sum_{d\mid k!}1/d$ is nondecreasing by divisibility. We will show that for every $k\ge7000$,

$$F(2k-1)>F(k)+1.$$

**Truncation.** Put $v=v_p(k!)$. The factorization of the divisor sum gives

$$F(k)=M(k)\prod_{p\le k}(1-p^{-v-1}).$$

For $u=\lfloor k/p\rfloor\ge1$, we have $v\ge u$ and $k+1\le p(u+1)$. Also $(u+1)^2\le 8\cdot 2^{u-1}$ by checking $u=1,2$ and using $(u+2)^2\le 2(u+1)^2$ from $u=2$ onwards. Consequently

$$(k+1)^2\le 8p^{u+1}\le 8p^{v+1}.$$

For $k\ge2$ the product has at most $k+1$ factors, each at least $1-8/(k+1)^2\ge0$. Bernoulli’s inequality yields

$$M(k)\left(1-\frac8{k+1}\right)\le F(k)\le M(k).$$

**Classical input.** Let $C=e^\gamma$ with $\gamma$ Euler’s constant. [Rosser and Schoenfeld (1962), p. 70, Theorem 8, (3.28)–(3.29)](https://doi.org/10.1215/ijm/1255631807) give, in the common range $x\ge286$,

$$C\left(\log x-\frac1{2\log x}\right)\le M(x)\le C\left(\log x+\frac1{2\log x}\right).$$

The crude $C\ge1.77$ suffices. Indeed, $\gamma\ge H_{100}-\log101$ by integral comparison. The sum of the first 17 Taylor terms of $\exp(H_{100})$ exceeds $101\cdot177/100$ by exact rational arithmetic.

**Constants.** Take $m=2k-1$ and $k\ge7000$. The following bounds are deliberately rounded outwards.

* $1/(2\log k)\le0.058$, since $k^2\ge 2^{25}$. This also holds for $m$.
* $\log m-\log k\ge0.69$, since $\log(2k/m)\le 1/m$.
* $8\log m/(m+1)\le0.007$. Use $\log m\le14\log2 + m/2^{14}-1$ and $m\ge13999$.

Thus the lower bound for $F(m)$ minus the upper bound for $F(k)$ is at least

$$C(0.69-2\cdot0.058-0.007)=0.567C\ge1.00359>1.$$

In particular the gain can be iterated, so all thresholds exist.

## Closing the small range

The following are the least indices, in order from $n=2$ to $16$.

```text
3  5  9  14  23  43  79  149  263  461  823  1451  2549  4483  7879
```

For each proposed $k$, the Lean certificate checks $F(k-1)<n\le F(k)$ by integer cross multiplication. The valuations use Legendre’s first twelve quotients since $2^{13}>8100$. Primality through 8100 is tested by coprimality with $\min(90,p-1)!$, using the least factor of a composite. The table proves the desired inequality for $2\le n<16$. For $n\ge16$, monotonicity gives $k=a(n)\ge7879$, and the gain above implies $a(n+1)\le 2k-1$.

## Scope, attribution and verification

[A360895](https://oeis.org/A360895) already records the limiting ratio. A limit below two by itself proves only an eventual bound. [Arithmetic functions at factorial arguments](https://arxiv.org/abs/2308.09761) treats the growth of the divisor sum. This submission concerns the strict inequality at **every** index in Cloitre’s range. It makes no claim about the separate conjectural equality with [A091440](https://oeis.org/A091440). A December 28, 2026 search by sequence IDs, strict doubling, factorial abundancy, threshold and Mertens product found no earlier proof of this all-index bound. Independent review remains pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, Lean formalization and checks.

Run from this directory with the pinned Lean toolchain and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_thresholds.py
```

In [A061556.lean](A061556.lean), `FactorialThreshold.comparison` is unconditional. `doubling_gain`, `threshold_exists` and `strict_doubling` take the stated `ProductEstimate` as a hypothesis. The classical estimate and identification of its constant are supplied above, outside Lean. All other inequalities, the least-index definition, the finite threshold certificates and the passage to all indices are checked by kernel replay. The Python check instead builds each successive factorial one prime factor at a time, finds the thresholds by scanning from one and checks the Taylor bound.
