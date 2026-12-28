# How many factors fix each digit of a product of nines?

Kerry Mitchell asked in [A275106](https://oeis.org/A275106) and [A275107](https://oeis.org/A275107) on July 16, 2016 whether corresponding digits of the two limiting tails sum to nine after the units. These are the even and odd subsequences of [A027878](https://oeis.org/A027878), with digits read from right to left. See the pinned [even](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A275/A275106.seq) and [odd](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A275/A275107.seq) entries.

**Yes.** More generally, in any integer base $b\ge2$, put

$$
P_n=\prod_{k=1}^n(b^k-1),\qquad
d_i(x)=\left\lfloor x/b^i\right\rfloor\bmod b.
$$

The last $n+1$ digits of $P_n$ and $P_{n+2}$ coincide, and the very next digits differ. Leading zero padding is allowed. Hence $d_i(P_n)$ is constant within each parity as soon as $n\ge i$. The two limiting units are 1 and $b-1$. At every higher place the limiting digits sum to $b-1$.

## Proof

Everything follows from the adjacent sum

$$
P_n+P_{n+1}=b^{n+1}P_n.
$$

The initial product is 1, so by induction no product is divisible by $b$. Subtract the identity at $n$ from the one at $n+1$. The difference $P_{n+2}-P_n$ is divisible by $b^{n+1}$. Divisibility by $b^{n+2}$ would force $b\mid P_n$, giving the sharp cutoff even for composite bases.

For $1\le j\le n+1$, reduce the two summands in the adjacent sum modulo $b^j$. Their remainders add to a positive multiple of $b^j$ strictly below $2b^j$, hence exactly $b^j$. Subtract the equations for widths $i+1$ and $i$ when $1\le i\le n$. The difference is $b^i$ times the sum of the two digits at place $i$, and is also $b^{i+1}-b^i$. Cancel $b^i$. At the units place the sum is instead $b$, with the digits fixed by $P_0=1$ and $P_1=b-1$.

## Source comparison and replay

OEIS uses one-based indices. The [Lean source](A275106.lean) uses place $i=n-1$ in `ComplementaryTails.decimal`. The theorem permits independent choices of the two products. `stable` establishes the limiting interpretation, `sharp` the first changed place, and `units` and `complement` the general radix formulas. The two entries express one conjecture.

```sh
lake exe cache get
sh reproduce.sh
python3 check_digits.py
```

Lean replay checks all five declarations with the standard axioms. Python 3.9+ checks bases 2–36 and compares direct decimal multiplication and signed subset sums with the two 300-digit tables ([even](https://oeis.org/A275106/b275106.txt), [odd](https://oeis.org/A275107/b275107.txt)). Each reference digest hashes the 300 digits as bytes from 0 to 9 in source order. These are finite checks only.

The product and the observation are prior work. The argument uses elementary congruences. Searches for both identifiers and the limiting digits of A027878 found no earlier proof of the observation. Historical priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the argument, formalized it, ran the checks and prepared this package.

The original [pull request #180](https://github.com/sarveshkapre/discoveries/pull/180) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
