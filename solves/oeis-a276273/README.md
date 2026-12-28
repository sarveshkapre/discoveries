# Why two applications of Gray code give the greedy mixed pairs

Eric Angelini and Jean-Marc Falcoz defined [A276273](https://oeis.org/A276273)
on 26 August 2016. Peter Munn proposed the formula on 12 August 2023
([revision 15](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A276/A276273.seq)).
Write $G(i)=i\mathbin{\mathrm{xor}}\lfloor i/2\rfloor$ for
[A003188](https://oeis.org/A003188), and let $w$ count binary ones.
Then for every $i\ge0$,

$$a(i+1)=1+w(G(G(i))).$$

In fact this value is the smallest at position $i+1$ among **all**
sequences satisfying the seed, parity and recovery rules.

## Indexing the rule

Put $f(i)=a(i+1)$. We have $f(0)=1$, and the parities repeat
odd, even, even, odd. An adjacent pair has odd sum exactly when its
first index is even. Replacing all such pairs by their minima means

$$\min(f(2j),f(2j+1))=f(j).$$

Greediness asks for the least value at each step that still permits
an infinite continuation satisfying all three conditions.

## Proof

Paul D. Hanna recorded the following form of
[A064706](https://oeis.org/A064706) in 2004. In the double application
of $G$, the two copies of $\lfloor i/2\rfloor$ cancel under XOR, leaving
$D(i)=i\mathbin{\mathrm{xor}}\lfloor i/4\rfloor$.

Set $v(i)=1+w(D(i))$. Removing the low bit of $D(i)$ leaves
$D(\lfloor i/2\rfloor)$. Thus

$$v(i)=v(\lfloor i/2\rfloor)+((i+\lfloor i/4\rfloor)\bmod 2).$$

The two children of $j$ add complementary bits to $v(j)$, so their
minimum is $v(j)$. The recurrence and $v(0)=1$ give, by induction,

$$v(i)\equiv 1+i+\lfloor i/2\rfloor \pmod 2.$$

This is precisely the required four-term pattern. Thus $v$ itself
is a consistent infinite continuation.

Let $f$ be any other admissible sequence. Suppose inductively that
$f(\lfloor i/2\rfloor)\ge v(\lfloor i/2\rfloor)$ for $i>0$.
Recovery forces $f(i)$ to be at least the parent value. It has the
same parity as $v(i)$, which exceeds its own parent by at most one.
Consequently $f(i)\ge v(i)$. This proves the stronger comparison.
At the first disagreement a greedy sequence could use the smaller
value from $v$ and its entire suffix, a contradiction.

One child always increases by one, so induction also gives an occurrence
of every positive integer.

## Verification and attribution

From this directory with elan and Python 3.10 or newer, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_pairs.py
```

[Lean](A276273.lean) checks Hanna's identity, the positions of the mixed
pairs, admissibility, the pointwise lower bound and the equivalence
`MixedPairs.formula` between the greedy rule and Munn's expression.
`MixedPairs.occurs` verifies the occurrence claim. The Python script
constructs values from the parent and the required parity, checks 200,000
terms and 100,000 mixed pairs, and compares the first 10,004 terms to
the digest of [Falcoz's table](https://oeis.org/A276273/b276273.txt).

The expression is Munn's. A [2024 implementation entry](https://github.com/gfis/joeis-lite/blob/4f07eda6164f1e625b5b657ca8dbc2d294974f78/internal/fischer/aman/2024-07-24.ack.man)
also uses the formula. Searches for A276273, mixed pairs, the parity
pattern and the double Gray permutation on 28 December 2026 found no
earlier proof of the greedy equivalence. Independent review is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof,
Lean formalization, test and exposition.

The original [pull request #201](https://github.com/sarveshkapre/discoveries/pull/201) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
