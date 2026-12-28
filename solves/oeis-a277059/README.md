# The least multiplier for long repunits to contain every nonzero digit

[Andrei Zabolotskii and Altug Alkan, September 26, 2016](https://oeis.org/A277059)
ask for the least $K$ for which $K R_\ell$ contains each of $1,\ldots,n-1$
in base $n$ for **all sufficiently large** $\ell$. Here
$R_\ell=(n^\ell-1)/(n-1)$. A zero is allowed. For example, the least
decimal multiplier is 11115. The long products start with 1234 and end
with 8765, with a growing string of nines between them.

The [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A277/A277059.seq)
conjectures three formulas. With $m\ge1$ and
$S_j=(n^{2j}-1)/(n^2-1)$, [A277059.lean](A277059.lean) proves all three.

| Base | Least multiplier | Lean theorem in `RepunitCover` |
| --- | --- | --- |
| $2m$ | $R_m+m-1$ | `even` |
| $4m+1$ | $(n^2+1) S_m / 2 + m$ | `oddPlus` |
| $4m-1$ | $(n^2+1) S_{m-1} / 2 + m + n^{2m-1}$ | `oddMinus` |

`Works` puts the length threshold before the universal quantifiers over
length and digit. `Least` proves the property and compares with *every*
other multiplier having it, even with a different threshold. `Shows`
reads a digit by division and remainder. A position above the leading
digit can only give zero, so leading padding has no effect.

## A finite test

Write a positive multiplier as $(n-1)q+r$ with $1\le r<n$. Fix
$L$ with $q<n^L$. For $\ell\ge L+2$, the product has the following
blocks from left to right.

1. The $L$ digits of $q$, padded on the left.
2. $\ell-L-1$ copies of $r$, then one digit $r-c$.
3. The $L$ digits of $W$, where $W+q=rR_L+c n^L$ and $0\le W<n^L$.

Indeed, multiply out $q(n^\ell-1)+rR_\ell$. Subtraction of $q$ in
the last block borrows $c\in\{0,1\}$ from the middle. Pair corresponding
digits $a,b$ of the two outside blocks. With borrows $e,d$ to the left
and from the right of a pair, we have

$$a+b+d=r+ne.$$

The leftmost borrow is $c$, the rightmost incoming borrow is zero.
Thus the nonzero digits are covered exactly when they occur among the
pairs together with $r$ and, if $c=1$, $r-1$. This is `works_iff`.
The candidate below fixes $L$. Every smaller multiplier has a quotient
no larger than the candidate's, so the same test applies (`minimize`).

## Counting and ordering the pairs

Call a pair high when $e=1$ and write $H$ for the number of high pairs.
Summing the digit equations over all pairs gives $Lr+(n-1)H+c$.
A second sum weights each digit $x$ by $\max(x-r,0)$. A low pair has
weight zero. A high pair has weight $n-r-d$, since both digits are
at least $r$. Therefore

$$\frac{(n-r)(n-r-1)}2 \le (n-r)H.$$

Equality forbids consecutive high pairs. This gives $2H\le L+c$
in the equality case, with alternation when $2H=L+c$ (`packed_step`).

The candidates use the following lists of pairs, written most significant
first. The paired digits sum according to the displayed borrow rule and
cover the required interval together with the middle digits.

* **Even**, $L=m-1$, $r=n-1$. Use $(i,n-1-i)$ for $1\le i<m$.
* **Plus**, $L=2m-1$, $r=2m$. Start with $(r+1,n-1)$. For
  $1\le i<m$ append $(i,r-1-i)$ then $(r+i+1,n-i-1)$.
* **Minus**, $L=2m-1$, $r=2m$. Start with $(1,r-1)$. For
  $1\le i<m$ append $(i,r-1-i)$ then $(r+i,n-i)$.

To see why a smaller multiplier is impossible, put $T=2H+r$.
The weight bound gives $T\ge n-1$. Whenever the ordinary sum gives
$(n-1)T+s=(n-1)n$ with $s>0$, we must have $T=n-1$ and $s=n-1$.

* In the even case a leading borrow would force $a=r=1$, since
  the first quotient digit is at most one. The middle then adds
  no new positive digit, leaving too few slots. With $c=0$ the
  slots are an exact permutation, giving $s=r$. Hence $r=n-1$.
  The least possible successive quotient digits are $1,2,\ldots,m-1$.
* In the plus case $c=1$ is necessary for enough slots, and the
  permutation gives $s=2r$. Hence $r=2m$ and $H=m$. The borrows
  alternate starting high. The first high quotient digit is at least
  $r+1$ since $r$ already occurs in the middle.
* In the minus case a leading borrow again forces $a=r=1$.
  The pairs alone would be a permutation, giving
  $(n-1)H+1=(n-1)L$, impossible. With $c=0$ there is one surplus
  digit. Its value is odd since $(L+1)r+(n-1)H$ is even while
  $n(n-1)/2$ is odd. All slots are therefore positive. For $m>1$
  the quotient must start with 1,1 to compete with the candidate.
  The surplus is 1 and $r>1$, since a third 1 cannot fit. This gives
  $s=2r-2$, hence $r=2m$ and $H=m-1$. The second pair starts
  with $1<r$, so it is low. After dropping the first pair the
  remaining pairs alternate starting low. For $n=3$ positivity
  forces the first quotient digit to be 1 and $r\ge2$ directly.

In each alternating tail the low quotient digits are distinct positive
integers and the high ones are distinct integers above $r$, excluding
any high digit already used. `blocks_le` formalizes the lexicographic
comparison at the first possible difference. Finally `asc_read` and
`blocks_read` telescope the place values to give the formulas in the table.

## Scope and attribution

[A277057](https://oeis.org/A277057) describes the decimal example and
[A277058](https://oeis.org/A277058) records finite rows. The earlier
[proof by xor2k](https://github.com/lefttosolve2/open-math-agents/pull/53895)
for [A277056](https://oeis.org/A277056) requires **all** digits, including
zero, and concerns even bases greater than four. Its minimum differs
even in base ten. The result here treats the nonzero-digit question in
every base. A later comparison on December 28, 2026 supersedes the original search conclusion. Blake Stone’s archive already covers all three classes of bases for the least multiplier.

[Stone’s earlier solution](https://github.com/blakestone-x/math/commit/4783d59212b69c9446c4926e1708620710116657)

Historical
priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI
Codex developed the argument, wrote the Lean proof, exposition and checks,
and ran the verification. The formulas are due to the original proposers.

## Reproduction

From this directory, with the pinned Lean toolchain and Python 3, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_digits.py
```

The shell script compiles the proof, prints the axioms of the three
theorems and replays the module with `leanchecker`. The reported axioms
are `propext`, `Classical.choice` and `Quot.sound`. The Python script
uses direct multiplication. It matches all 12 listed values, tests four
lengths for each base from 2 to 150, and tests every smaller positive
multiplier at one length for bases through 12. Those finite tests do
not establish eventual coverage or minimality. Lean proves both.

The original [pull request #174](https://github.com/sarveshkapre/discoveries/pull/174) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
