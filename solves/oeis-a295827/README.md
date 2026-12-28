# Preserving the number of ones with an odd multiplier

Rémy Sigrist's [A295827](https://oeis.org/A295827) (28 November 2017,
[revision 24](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A295/A295827.seq))
minimizes the odd integer $k>1$ satisfying $w(nk)=w(n)$, where $n$ is positive
and $w$ counts ones in binary. An empty set gives $-1$.

Both observations marked “Apparently” hold.

* The value is $-1$ exactly for $n=2^t$ with $t\ge 0$.
* For $e\ge 1$, the value at $2^e+1$ is $4^e-2^e+1$, the term of
  [Simon Plouffe's A020515](https://oeis.org/A020515). The question asks for $e>1$.

For example, $5\cdot 13=65=2^6+1$. Two ones survive. To see why no
smaller odd multiplier works, it suffices to rule out exponents 3, 4 and 5.

## Moving all but one bit

Factor $n=2^t d$ with $d$ odd. Dropping the common shift in $n$ and $nk$
preserves each weight. When $d=1$ we would need an odd integer of weight
one larger than 1, which is impossible.

Now take $d>1$ and let $b=2^{\varphi(d)}$. Euler's theorem gives
$b\equiv1\pmod d$. Form

$$y=(d-1)b+1.$$

This shifts every set bit of $d$ except the units bit, which stays in place.
Thus $w(y)=w(d)$. Also $y>d$ and $d\mid y$, so $y/d$ is a qualifying odd
integer. No bound on the least multiplier is needed here.

## The next two-bit multiple

Write $x=2^e$. Every admissible product $(x+1)k$ is odd with precisely two
ones, hence equals $2^j+1$ for some $j>e$. Since
$(x+1)(x^2-x+1)=x^3+1$, the exponent $3e$ works. There are two possibilities
for a smaller exponent.

* If $j=e+r$ with $1\le r\le e$, subtract $2^j+1$ from $(x+1)2^r$.
  The difference $2^r-1$ would be a positive multiple of $x+1$ smaller than $x+1$.
* If $j=2e+r$ with $1\le r<e$, subtract $(x+1)(x-1)2^r$ from $2^j+1$.
  This time the impossible difference is $2^r+1$.

This proves minimality, including the endpoint $e=1$.

## Checks and attribution

In this directory with Lean via elan and Python 3.10 or newer, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_multiples.py
```

[Lean](A295827.lean) defines weight by summing `Nat.digits 2`.
`OddMultiples.no_multiplier` is the equivalence for an empty admissible set.
`OddMultiples.least` is an `IsLeast` statement proving both attainment and
minimality. Kernel replay uses the pinned Lean and Mathlib revisions.
The separate Python check enumerates odd multipliers or fixed-weight products
in increasing dyadic intervals. It matches the SHA-256 of all 8,192 rows in
[Sigrist's table](https://oeis.org/A295827/b295827.txt) and checks the
formula for exponents through 64. The finite comparison uses the odd-part
reduction and the immediate weight-one case.

The [related A292849](https://oeis.org/A292849) fixes the multiplier and
minimizes the other factor. Pontus von Brömssen's 2021 complementary-block
argument there proves a bound in that direction. The code in
[OEIS-Python](https://github.com/Radcliffe/OEIS-Python/blob/23e194a12e9a7e8416341661e81d441c09dc0b55/src/oeispy/A295/A295827.py)
implements the search and treats powers of two specially. The observations
and numerical values are Sigrist's. The contribution here is a proof of
both uniform claims. Searches on 28 December 2026 for the sequence IDs,
odd multiples and equal binary Hamming weights found no earlier proof of
the two claims. Independent review is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof,
formalization, test and exposition.

The original [pull request #198](https://github.com/sarveshkapre/discoveries/pull/198) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
