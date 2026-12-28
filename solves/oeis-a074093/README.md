# Mean number of preimages after subtracting the largest proper divisor

Amarnath Murthy’s [A074093](https://oeis.org/A074093) (19 August 2002) counts the integers $k\ge2$ for which subtracting the largest proper divisor of $k$ gives $j$. On 21 August 2002 Benoit Cloitre predicted that the sum through $N$ is asymptotic to $CN$ for a constant beginning with 1.6. See the [dated source record](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A074/A074093.seq).

We prove that assertion. With $p,q$ ranging over primes, the constant is

$$
C=1+\sum_{p}\frac{1}{p(p-1)}\prod_{q<p}\left(1-\frac1q\right).
$$

The Lean proof gives convergence and $1.6<C<1.7$ using finite residue counts. A separate integer calculation below gives $1.612517791<C<1.612517799$.

## Proof

Let $p$ be the least prime factor of $k$. The largest proper divisor is $k/p$, since division reverses the order on positive divisors. The difference $f(k)=k-k/p$ is at least $k/2$. Hence all preimages of $j$ lie between $2$ and $2j$. If $j$ is odd, the factorization $j=(p-1)(k/p)$ forces $p=2$, so $k=2j$ is the unique preimage.

Write $S(N)=\sum_{j=1}^N a(j)$. Count by preimages. Each integer from $2$ to $N$ contributes once. For $k>N$ with least prime factor $p$ the exact condition is

$$
N<k\le N+\left\lfloor\frac{N}{p-1}\right\rfloor.
$$

For each fixed $p$ the indicator of this least-factor class is periodic. Divisibility by $p$ is required and divisibility by every smaller prime is forbidden. By the Chinese remainder theorem the fraction of matching residues is

$$
\delta_p=\frac1p\prod_{q<p}(1-1/q).
$$

In any interval the count differs from its length times this fraction by at most one period. The sum of the contributions for $p\le r$, divided by $N$, therefore tends to $\sum_{p\le r}\delta_p/(p-1)$.

The remaining classes share **one** interval. All their members satisfy $N<k\le N+\lfloor N/r\rfloor$ and are odd when $r\ge2$. Their combined count is at most $\lceil\lfloor N/r\rfloor/2\rceil$. After division by $N$ the limiting error is at most $1/(2r)$. Letting $r$ grow proves the assertion.

## Formal proof

[DivisorPreimage](A074093.lean) works directly with the largest-divisor property and the original summatory count. For each integer $d\ge2$ it computes the fraction of one period with least factor $d$. Composite $d$ contribute zero. It uses period 420 up to seven and $d!$ thereafter, so the convergence argument needs no prime distribution estimates.

- `largest` and `mem_preimages` establish the divisor and the exact preimage domain. `odd` gives the singleton count.
- `finite_bounds` bounds the unnormalized error by the total of the periods plus one, with an extra $N/(2r)$ on the upper side. `brackets` bounds the limiting constant by the partial mean and that mean plus $1/(2r)$.
- `leading_digit` uses the exact partial mean $506/315$ at seven. `average` and `asymptotic` prove both limit normalizations.

## Reproduction

Run in this directory with the pinned Lean toolchain and Mathlib revision.

```sh
lake exe cache get
sh reproduce.sh
python3 check_mean.py
```

The shell script reports the axioms for all eight targets and replays the module with `leanchecker`. [The Python check](check_mean.py) directly assigns proper divisors in increasing order. It gives $S(100000)=161254$. To reproduce the termwise comparison, save [Antti Karttunen’s file](https://oeis.org/A074093/b074093.txt) locally and run `python3 check_mean.py b074093.txt`. All 100,000 terms matched.

The tighter decimal bounds use the product formula, with every division rounded outward in units of $10^{-20}$. At cutoff $r=5\,000\,000$, the remaining product is at most its current value. The sum of $1/(j(j-1))$ over all integers $j>r$ is $1/r$, which bounds the corresponding prime sum. Including this tail gives numerators 161251779112879800154 and 161251779840840143322 over $10^{20}$. The product conversion and this numerical refinement are separate from the Lean targets.

## Attribution and comparison

[A060681](https://oeis.org/A060681) already describes the forward operation via the least prime factor. The OEIS record for A074093 includes Cloitre’s prediction, Jayanta Basu’s direct count and Karttunen’s table. Searches on 28 December 2026 by both identifiers, Cloitre’s name, largest-divisor and preimage terminology, and the decimal prefix of the constant found no earlier proof of this specific asymptotic. The periodic counting and residue tools are classical. Historical priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed this proof, Lean formalization and independent checks.

Submitted via the sunidhiashtekar account in [PR #209](https://github.com/sarveshkapre/discoveries/pull/209).
