# Mallows’s doubling conjecture for binary words

How much work can one save by sharing intermediate concatenations across
all binary words of the same length?

Write $C(n)$ for the least number of distinct intermediate words of
length strictly between 1 and $n$ needed to make every length-$n$ word.
Letters are free. Write $T(n)$ for the minimum number of multiplications
including the outputs.

**Theorem.** In an optimal construction at even length it suffices to
compute every half-length word first and then to use only balanced cuts.

$$
\begin{aligned}
 C(2n)&=C(n)+2^n &&(n\ge 2),\\
 T(2n)&=T(n)+2^{2n} &&(n\ge 1).
\end{aligned}
$$

These are the doubling questions of Colin Mallows, 31 August 2002,
[OEIS A075100](https://oeis.org/A075100) and
[A075099](https://oeis.org/A075099). See the source snapshots for
[intermediates](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A075/A075100.seq) and
[total cost](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A075/A075099.seq).
The first identity has a necessary exception at $n=1$ since $C(1)=C(2)=0$.
Both formulas express the same saving.

## Which programs are allowed?

In a straight-line program discard unused instructions, products by the
identity and repeated constructions of a word. Every factor of a useful
product now has strictly smaller positive length. Thus no word longer
than the targets is needed and each target costs one last instruction
for $n\ge2$. Conversely a finite pool of intermediate words is sufficient
if each member and each target has some cut into two letters or previously
available words, allowing one factor of each kind. Processing by increasing
length works because both factors are shorter. This is exactly `Program`
in the Lean file and explains $T(n)=C(n)+2^n$ for $n\ge2$, with $T(1)=0$.
The monoid and semigroup interpretations agree, as in Benoit Jubin’s
comment on the entries.

## Two construction estimates

Writing $N=2^n$ and $c=C(n)$, we will need

$$
4c\le N+8,\qquad (c-1)^2+2<4N\qquad(n\ge3).
$$

The balanced construction already proves $C(2k)\le C(k)+2^k$ for $k\ge2$.
For length $2k+1$ make all length-$k$ words and retain the length-$(k+1)$
words starting in 1 or ending in 0. There are $2^k+2^{k-1}$ of the latter.
When the middle bit of the target is 0 take the longer piece on the left.
When it is 1 take it on the right. Hence $C(3)\le3$ and

$$
C(2k+1)\le C(k)+5\cdot 2^{k-1}\quad(k\ge2).
$$

To check the first estimate induct on length. With $X=2^k$, the bounds
for four times the cost are $5X+8$ and $11X+8$, respectively. These
suffice since $5X\le X^2$ and $11X\le2X^2$ for $X\ge8$. At $k=2$
use $C(2)=0$ to get bounds 4 and 10 on the costs.

For the second estimate at even lengths, $4c\le5X+8\le7X$ for $X\ge4$.
At odd lengths with $X\ge16$, $16(c-1)\le44X+16\le45X$.
Here $(45/16)^2 < 8$ with enough slack for the additive 2.
The small odd lengths 3, 5, 7 have upper bounds 3, 10, 23, respectively.
These arguments are `coarse` and `square_bound` in Lean.

## Counting the cuts

Consider any program for length $2n$ with $n\ge3$. Let $s,r,l$ count
intermediates shorter than, equal to and longer than $n$. Put $m=N-r$.
If $m=0$, the short words suffice to build every length-$n$ word.
So $s+r+l\ge c+N$.

Suppose $m\ge1$. A fixed long word can be paired only with words of
one prescribed length, in either order. At that length there are at most

$$
K=\begin{cases}\max(2,s)&s\le4,\\ s-1&s\ge5.\end{cases}
$$

Indeed there are just two letters and four words of length two. At a
length of at least three, constructing even one such short word requires
a factor of length at least two and strictly smaller than that word.
This uses one of the $s$ places outside the prescribed length.
The saving of one place matters in the bound.

The balanced cuts yield at most $r^2$ different targets. Every other
cut has exactly one long factor. Therefore

$$
N^2\le r^2+2Kl,\qquad m(2N-m)\le2Kl.
$$

If the program beats the balanced construction, integrality gives
$l\le c+m-1-s$. We show instead that

$$
G(m)=m(2N-m)-2K(c+m-1-s)>0.
$$

It suffices to check 1 and $N$ by concavity.

* For $s\ge5$, $K=s-1$. Completing the square gives
  $2K(c-s)\le(c-1)^2/2<2N-1$ and
  $2K(c+N-1-s)\le(c+N-2)^2/2\le25N^2/32<N^2$.
* For $s\le4$, the subtracted term at 1 is at most $4c$ for $K=2$,
  $6(c-3)$ for $K=3$, and $8(c-4)$ for $K=4$. All are smaller than
  $2N-1$ by $4c\le N+8$ and $4c\le2N-4$ (use $c\le3$ when $N=8$).
  At $N$ the corresponding bounds are $4(c+N-1)$, $6(c+N-4)$,
  $8(c+N-5)$. All are smaller than $N^2$ for $N\ge8$ by $4c\le N+8$.

This contradicts the cut count. For $n=2$, $s=0$ and $16\le r^2+4l$,
which excludes $r+l\le3$. This proves the lower bound in every case.
The conversion to $T$ now gives the second identity.

## Comparison and reproduction

[The earlier computation in Siddhartha Mahajan’s repository](https://github.com/Siddhartha-Mahajan/oeis-sequences-audit/blob/0da016565a2069af594324c2b3a91fe436605c6d/entries/exact_terms/A075099/MANUSCRIPT.md)
reports the exact total at lengths 7, 8, 9, 10 and 12, the balanced
upper bound and a construction at 11. In particular it already settles
the separate length-seven guess with 151 multiplications. The theorem
here is the lower bound at **all** even lengths. The problem of
[representing word sets by partial words](https://doi.org/10.1016/j.tcs.2015.06.038)
uses a different cost model. Searches on 28 December 2026 by both
identifiers, Mallows, binary concatenation programs and free monoid
multiplication counts found no earlier general proof. Priority remains
subject to review.

Run in this directory with the pinned Lean version and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_words.py
```

`BinaryProgram.doubling`, `first` and `total_doubling` cover the two
formulas and the exception. Lean constructs programs and proves optimality
without an integer optimizer or any externally supplied finite values.
The separate script exhausts all intermediate pools at lengths 1 to 4,
verifies explicit programs through length 16 and independently checks
the counting inequality over all potentially cheaper integer triples
for $3\le n\le9$.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
proof, formalization and checks. Independent review pending.
