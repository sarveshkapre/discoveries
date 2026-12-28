# Integral decimal digit means grow faster than the proposed scale

[OEIS A061383](https://oeis.org/A061383), introduced by Amarnath Murthy on May 3, 2001, lists nonnegative integers whose digits have integer arithmetic mean. The list is increasing with $a(0)=0$. Charles R. Greathouse IV asked on February 6, 2013 about lower and upper comparisons with $n\log n$ in the [entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A061/A061383.seq).

**The upper comparison fails, even with any fixed multiplier.** For every fixed integer $p\ge0$,

$$\frac{n(\log n)^p}{a(n)}\longrightarrow0.$$

In particular the proposed lower comparison holds. The argument below also gives the sharper scale $\Theta((n\sqrt{\log n})^\gamma)$ with $\gamma\approx1.006644555$. The quotient on this sharper scale has no limit.

## The elementary bound, verified in Lean

Write $s(m)$ for digit sum and $P(x)=1+x+\cdots+x^9$. For each length $k$, allowing leading zeros gives the identity

$$\sum_{0\le m<10^k} x^{s(m)}=P(x)^k.$$

An actual $k$-digit member has $s(m)\le4k$ or $s(m)\ge5k$. Padding is used only to bound the sum, never to test membership. Put $x=16/17$. On the first tail $x^{s(m)-4k}\ge1$ and on the second $x^{5k-s(m)}\ge1$. Summing both weights bounds the number of such members by

$$\left(\frac{P(x)}{x^4}\right)^k+\left(x^5P(1/x)\right)^k\le 2(9.85)^k.$$

The two bases are equal by reflection, and the inequality is rational arithmetic. Summing over lengths, including zero separately, gives at most $3(9.85)^k$ members below $10^k$.

Repunits guarantee infinitude. If $a(n)$ has $k$ digits and $n>0$, then $10^{k-1}\le a(n)<10^k$, $n\le a(n)$ and $n\le3(9.85)^k$. Therefore

$$\frac{n(\log n)^p}{a(n)}\le30(\log 10)^p k^p(0.985)^k\longrightarrow0.$$

This settles both comparisons in the question.

## A sharper order and a fluctuation, proved here in writing

Let $t$ be the solution in $(0,1)$ of $tP'(t)/P(t)=4$. The derivative of this mean with respect to $\log t$ equals the variance $v$ of the distribution $\Pr(D=j)=t^j/P(t)$ on $0,\ldots,9$. In particular the mean increases strictly from 0 to 4.5. Set

$$\rho=P(t)/t^4=9.849162517633\ldots,\qquad \gamma=\log 10/\log\rho>1.$$

For a fixed first digit $d=1,\ldots,9$, the count with sum exactly $4k$ is

$$[z^{4k-d}]P(z)^{k-1}\sim\frac{t^d}{P(t)}\frac{\rho^k}{\sqrt{2\pi k v}}.$$

To see this, take $k-1$ independent copies of $D$. Their target sum is a fixed distance $4-d$ from the mean. The corresponding probability is asymptotic to $1/\sqrt{2\pi k v}$. Indeed the centered characteristic function $\phi$ has expansion $1-vu^2/2+O(|u|^3)$ and modulus strictly below one for $0<|u|\le\pi$ by the consecutive support. In Fourier inversion the part outside any small neighborhood of zero decays exponentially. Inside it, set $u=w/\sqrt{k-1}$. The shift factor tends to one and the integrand is dominated by $\exp(-vw^2/4)$, so the Gaussian integral gives the claimed probability. Undoing the weights gives the coefficient estimate. This is also the large-powers method in [Flajolet and Sedgewick, *Analytic Combinatorics*, Theorem VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603).

Complementing all digits gives the corresponding $5k$ contribution with $t^{9-d}$ in place of $t^d$. For $d=9$ this uses a padded leading zero, which is valid in the suffix calculation. All remaining integer means together contribute at most $2(t\rho)^k$ by the two tail bounds at $3k,6k$. Thus the number of $k$-digit members is asymptotic to

$$\left(2-\frac{1+t^9}{P(t)}\right)\frac{\rho^k}{\sqrt{2\pi k v}}.$$

Counts up to length $k$ have the same order, since the ratio of two consecutive length counts tends to $\rho>1$. Whenever $a(n)$ has $k$ digits, the counts up to lengths $k-1$ and $k$ give $n=\Theta(\rho^k/\sqrt{k})$. Hence $k=\Theta(\log n)$ and inversion gives the asserted order.

**Why no constant works.** For $j=1,\ldots,9$ let $N_j(k)$ count members below $j10^{k-1}$. Exact digit complementation pairs the leading-1 and leading-8 members, so

$$N_2(k)-N_1(k)=N_9(k)-N_8(k).$$

For each fixed $j$, $a(N_j(k))\sim j10^{k-1}$. To see this, prescribe the first digit $j$ followed by any fixed number of zeros. For sufficiently large $k$ the remaining digits can realize sum $4k-j$, since they can make every sum from zero to nine times their number. This puts a member arbitrarily close to the threshold in relative terms.

If the normalized quotient converged, its limit would be finite and positive by the order bound. Since all $\log N_j(k)$ are asymptotic to $k\log\rho$, taking ratios at these indices would give $N_j(k)/N_1(k)\to j^{1/\gamma}$. The exact equality would then require $2^{1/\gamma}-1=9^{1/\gamma}-8^{1/\gamma}$, contradicting strict concavity.

## Reproduction and scope

```sh
lake exe cache get
sh reproduce.sh
python3 check_digits.py
```

[Lean](A061383.lean) uses the actual decimal expansion and `Nat.nth`. In namespace `IntegralMean` see `moment`, `layer_bound`, `count_bound`, `faster` and `eventually_exceeds`. The kernel replay checks the full answer to Greathouse’s question with standard axioms. The sharper asymptotic and nonconvergence argument above are outside Lean.

Python matches the comma-joined second-column digest of [Zumkeller’s 10,001 entries](https://oeis.org/A061383/b061383.txt), brackets the rate with exact fractions and counts by leading digit through 160 digits. The printed asymptotic ratios are diagnostics.

Searches by A061383, Murthy, Greathouse, integer digit averages, growth and decimal digit-sum tails found membership tests and general coefficient estimates, with no earlier solution found for this sequence. Historical priority and independent review remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
