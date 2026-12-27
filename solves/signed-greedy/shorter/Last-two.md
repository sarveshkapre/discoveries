# Last coefficient 2 or −2

**Proposition.** Suppose the integer coefficients add to one and the last coefficient is $u=\pm 2$. If there are at most five coefficients, the gaps of the greedy sequence are eventually periodic. The conclusion holds from any strictly increasing integer seed of the required length.

Here is a slightly more general version. Write the rule as $(c_0,\ldots,c_{h-1},u)$ and let $J$ be the set of indices of the **odd** coefficients before $u$. There is no bound on $h$ if either

* $|J|=1$, or
* $J=\{b,b+r,b+s\}$ with $0<r<s$ and $\gcd(r,s)\le 2$.

For $h\le 4$ these are the only possibilities. The sum of the first $h$ coefficients is odd, and any three of four consecutive positions have differences with greatest common divisor one. A nonzero last coefficient different from 1 guarantees survival by [Thanh, Proposition 3.5](https://zenodo.org/records/25410610). Indeed at each step only finitely many trials can hit an old term, equal their own mark or be old marks.

## Why a large gap needs a long progression

Put $C=\sum |c_i|$, including $u$. A completed block of span $s$ ending at $x$ has mark within $Cs$ of $x$, since the coefficients sum to one. At a record gap $G$ following $y$, an earlier block marking the interval $[y+G/2,y+G)$ has span between $G/(2C)$ and $hG$. It lies entirely inside $[y-(C+1)hG,y]$. Each gap contributes to at most $h$ block spans. Thus there are at most $2C(C+1)h^2$ such blocks.

At most one trial equals its own mark. All the other failures in the second half of the gap, apart from the bounded number just counted, must mark earlier choices. Consecutive such trials mark a progression with step $u$. If record gaps are unbounded, this gives arbitrarily long progressions of step 2 in the chosen set.

## A pattern forced by parity

Translate the middle of each such progression to zero. The translation moves each mark by the same amount as the choices. For every fixed radius only finitely many patterns occur. By successively passing to subsequences with the patterns on $[-n,n]$ fixed, we obtain a set of integers containing every even integer. List it in increasing order as $(x_i)_{i\in\mathbb Z}$ with $x_0=0$. No mark from a block of consecutive $x_i$ can be in the set. Otherwise both the finite block and the offending chosen term would occur together in a sufficiently large original interval.

Write $p_i=1$ when $x_i$ is even and $p_i=0$ otherwise. There are no adjacent zeros. Every mark must be odd, so

$$
\sum_{j\in J}p_{i+j}=0\pmod 2
$$

for every $i$. A singleton $J$ is impossible. In the remaining case we may shift the index to remove $b$. Among $p_i,p_{i+r},p_{i+s}$ there must be either zero or two ones. If there are zero, each of the three successors is one, an impossibility. Thus there are always two ones.

Put $z_i=1-p_i$. We have the integer identity

$$
z_i+z_{i+r}+z_{i+s}=1.
$$

A block of $s$ bits determines the next bit and the preceding bit. Since there are only finitely many such blocks, the entire bi-infinite word is periodic. Now $z_{i+r+s}=1$ forces $z_{i+r}=z_{i+s}=0$, hence $z_i=1$. Summing over one period shows $z_{i+r+s}=z_i$ everywhere. Substituting this in the identity at $i+r$ and at $i+s$ gives

$$
z_{i+2r}=z_{i+s},\qquad z_{i+2s}=z_{i+r}.
$$

It follows that $3r$ and $3s$ are periods, so $3\gcd(r,s)$ is one as well.

For greatest common divisor one this gives a single 1 per three bits of $z$. For greatest common divisor two, each six-bit period of $z$ contains two ones, one on the even indices and one on the odd indices. This follows by summing the identity on each parity class, since both shifts are even. The two ones are at odd cyclic distance and cannot be adjacent. They must be opposite. In either case $p$ repeats $1,1,0$ up to a cyclic shift.

## The contradiction modulo four

The gaps are now $2,1,1$ up to rotation, because all even integers occur. After an even translation, the chosen residues modulo 4 are $0,2,3$. Take three consecutive blocks of the full length. In each column the entries have sum $0+2+3\equiv 1\pmod4$. The three marks must therefore sum to $1\pmod4$, since the coefficients sum to one. Yet all three must lie in the only missing residue, 1. Their sum is $3\pmod4$.

This contradiction bounds the gaps. The last few gaps, the nearby chosen integers and all pending marks relative to the endpoint then form a finite state by Thanh's Proposition 6.1. The same argument works for any fixed increasing seed. Repetition of a state proves eventual periodicity.

The [finite check](check_two.py) tests the short parity recurrences and the final congruence directly for up to five coefficients. It also tests the recurrence argument for larger shifts. These checks illustrate the written proof and do not enter the Lean development. The argument leaves other last coefficients open.
