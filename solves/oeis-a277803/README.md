# Almost every cubefree number needs a larger cube multiplier

Let $x_i$ be the $i$-th positive [cubefree number](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A004/A004709.seq)
and $k_i$ the [least positive multiplier](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A277/A277802.seq)
making $x_i k_i$ a cube. Both lists start at $i=1$.
David A. Corneth asked on November 1, 2016 in Peter Kagey's
[A277803](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A277/A277803.seq)
how many indices $1\le i<m$ satisfy $x_i<k_i$.

**Theorem.** Write $W(m)=\#\{1\le i\le m:x_i<k_i\}$. For every
integer $L\ge1$,

$$0\le m-W(m)\le L^2+\lfloor 2m/L\rfloor.$$

Choosing $L=\lceil m^{1/3}\rceil$ gives $O(m^{2/3})$ exceptions.
In particular $W(m-1)/m\to1$, with the strict endpoint in the question.

## Why a failed comparison forces a large square divisor

Suppose $x$ is positive and cubefree, $1\le k\le x$ and $xk=t^3$.
Write $x=dg$, $t=cg$, where $g=\gcd(x,t)$ and $\gcd(d,c)=1$.
Cancellation gives $d\mid g^2$. If a prime square divided $d$ then
its prime would divide $g$, contradicting cubefreeness of $x$.
Thus $d$ is squarefree and $d\mid g$. Writing $g=db$ now gives

$$x=d^2b,\qquad k=c^3db^2.$$

The inequality $k\le x$ implies $1\le b\le d$.
This argument includes the tie at $x=1$. It works with any such
multiplier, so it applies in particular to the least one.

## Counting the exceptions

For integers $N\ge1$ and $d\ge2$,

$$\lfloor N/d^2\rfloor\le
\lfloor N/(d-1)\rfloor-\lfloor N/d\rfloor.$$

Indeed the difference before taking floors is $N/(d(d-1))$.
Summing gives at most $\lfloor N/L\rfloor$ integers up to $N$
with a square divisor $d^2$ for some $d>L$. Also
$2\lfloor N/d^3\rfloor\le\lfloor N/d^2\rfloor$.
Summing from $d=2$ shows that at most half the integers up to $N$
can be excluded by cubes. Hence $x_m\le2m$.

For $d\le L$ there are at most $L^2$ pairs $(d,b)$ since $b\le d$.
For $d>L$ use the square-divisor bound with $N=2m$.
This proves the claimed estimate. For the stated limit, take $L$
large first and then let $m$ grow.

## Verification and prior work

The known density of cubefree integers in the A004709 record concerns
the enumeration itself. Kagey's A277802 defines the multiplier, and
Robert Israel's November 2016 comment characterizes equality in the
upper bound $k_i\le x_i^2$. The argument here counts failures of the
different comparison $x_i<k_i$. Searches by the three identifiers,
cube completion and density on December 27, 2026 located no earlier
proof of Corneth's estimate. Independent priority review is pending.

[Lean](A277803.lean) uses the increasing enumeration `Nat.nth` with
index zero for $x_1$. `CubeDensity.finite_bound` proves the integer
inequality for the first $m$ entries and `density_one` gives the
epsilon formulation with $m-1$ entries and denominator $m$.
With Lean 4.33.1 and pinned Mathlib, run from this directory

```sh
lake exe cache get
sh reproduce.sh
python3 check_comparisons.py
```

The separate check uses a sieve of cubes and scans successive perfect
cubes for each first divisible one. It found 9,771 successes and 229
exceptions among 10,000 indices. Running `python3 check_comparisons.py
b004709.txt b277802.txt b277803.txt` agreed with all 30,000 entries.
The files and their SHA-256 digests were

* [A004709, Amiram Eldar and T. D. Noe](https://oeis.org/A004709/b004709.txt)
  `19764796039ee4b4eae7ec86ccd9bcd7636da0e212797a541efa7422b19ad6be`
* [A277802, Peter Kagey](https://oeis.org/A277802/b277802.txt)
  `f1a04725de1befdd02832da55ef00000727e38b0c5933441d5faeb015eb5f9ae`
* [A277803, Peter Kagey](https://oeis.org/A277803/b277803.txt)
  `1ca1a2c06ff41c7fef7aeb9b570f67bba092a4978e214ac1743f737afa15aef1`

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof,
formalized it, wrote the exposition and ran the checks.

The original [pull request #173](https://github.com/sarveshkapre/discoveries/pull/173) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
