# The exact period of circular digit counts

In [A336668](https://oeis.org/A336668), Rémy Sigrist places the digits of
a positive integer on a circle. A digit $d$ at position $i$ must also occur
at position $i+d$, reading cyclically. [A336669](https://oeis.org/A336669)
counts eligible decimal strings of length $n$ without a leading zero.
The [29 July 2020 conjecture](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A336/A336669.seq) holds.

$$
a(n)=a(\gcd(n,2520))\qquad(n>0).
$$

More precisely, **the least eventual period is 2520**. It works from length
one. The maximum is attained exactly at multiples of 2520. The special count
$a(0)=1$ for the number zero is outside these statements.

## A word-level proof in any base

Fix a base $b\ge2$. Use the infinite repetition $f$ of a word, indexed
from zero. A valid length-$n$ word gives such a function with $f(0)>0$,
period $n$, and $f(i+f(i))=f(i)$ at every position. Conversely the first
$n$ digits of any such function give a valid word. This keeps the starting
point fixed throughout.

Let $L$ be any positive common multiple of $1,\ldots,b-1$.
If $f(i)=d>0$, induction gives $f(i+kd)=d$ for every nonnegative $k$.
In particular $f(i+L)=d$. If $f(i)=0$ but $f(i+L)=e>0$, applying the same
argument from $i+L$ for a further $(n-1)L$ steps gives
$e=f(i+nL)=f(i)=0$, a contradiction. Thus $L$ is a period even at the
zero digits.

The Euclidean algorithm now gives period $\gcd(n,L)$.
Every repetition with that period has period $n$ as well. So the *sets of
repetitions coincide*. Cutting down to the shorter word and repeating back
are inverse bijections. For decimal digits take $L=2520$.

## Why no smaller period eventually works

At length $L$ the set of repetitions contains the set for every other length.
For each $1\le d<b$, consider the word with digit $d$ exactly at multiples
of $d$ and zero elsewhere. This is valid at length $L$. At length $n$
it can represent the same infinite function only if $d\mid n$, by comparing
positions zero and $n$.

Hence the maximum is reached precisely at common multiples of the positive
digits. If $p$ is any eventual period, choose a sufficiently large multiple
$M$ of $L$. The maximum at $M$ must recur at $M+p$, so every $d$ divides
$p$. Conversely every such positive $p$ works by the gcd formula with
$L=p$. In decimal the required divisibilities by 8, 9, 5 and 7 already
force $2520\mid p$.

## Independent enumeration

For digit $d>0$ the forced positions form a union of classes modulo
$\gcd(n,d)$. Give each possible digit-class pair its own vertex. Two vertices
conflict exactly when their classes intersect, tested by congruence modulo
the gcd of their moduli. Choose an independent set and use zero for
uncovered positions. Requiring position zero to be covered removes all
leading-zero strings. Every word has one such encoding.

[The program](check_counts.py) counts independent sets by deletion and
inclusion. It computes the decimal maximum **1,717** at length 2,520 and
reproduces [Sigrist's table](https://oeis.org/A336669/b336669.txt) from
lengths 0 through 10,000 by digest. Direct enumeration for bases 2 through
10 and lengths 1 through 5 provides a second check. The numeric evaluation
is separate from the Lean theorem identifying all maximizing lengths.

## Verification and attribution

```sh
lake exe cache get
sh reproduce.sh
python3 check_counts.py
```

Run from this directory with the pinned toolchain and Python 3.
[Lean](A336669.lean) checks the finite word interpretation in
`CircularDigits.count_words`, the equality of sets in `word_reduction`,
the general criterion in `periods`, and the decimal results in
`decimal_count`, `decimal_period` and `decimal_maximum`.

Sigrist supplied the circular rule, observations, table and a
[PARI program](https://oeis.org/A336669/a336669.gp.txt) exploring
disjoint sets of forced positions. The argument above explains the
length reduction and gives the converse. No earlier proof was located in
searches on 28 December 2026. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account.
OpenAI Codex developed the proof, formalization and checks. Independent
review pending.
