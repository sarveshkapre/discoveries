# The first multiplier other than 2 occurs at size 96

In the comment to [A073110](https://oeis.org/A073110), Benoit Cloitre
(19 August 2002, [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A073/A073110.seq))
suggests that for $n>3$ the only integral multiplier attainable in

$$
S(\pi)=\sum_{i=1}^n\sigma(i+\pi(i))=m n^2
$$

is $m=2$. Here $\pi$ permutes $1,\ldots,n$ and $\sigma$ sums the positive
divisors, including the number itself.

**The smallest exception is $n=96$, with $m=3$.** This resolves the
comment. The sequence counts permutations for the specific target $2n^2$,
and those counts are unaffected.

## The example

Reverse the blocks $1,\ldots,23$ and $24,\ldots,96$ separately. In
the first block replace the transposition $(3,21)$ by two fixed points.
The result is an involution. Here is its entire score calculation.

| $i+\pi(i)$ | Multiplicity | $\sigma(i+\pi(i))$ |
|---:|---:|---:|
| 6 | 1 | 12 |
| 24 | 21 | 60 |
| 42 | 1 | 96 |
| 120 | 73 | 360 |

Thus $S(\pi)=12+21\cdot60+96+73\cdot360=27648=3\cdot96^2$.
Before fixing the two points, the block reversals overshoot by 12.
Replacing two copies of 60 by 12 and 96 removes exactly that excess.

## Why no smaller example exists

For every permutation, $S(\pi)\ge\sum_i(i+\pi(i))=n(n+1)>n^2$.
To bound the score from above for $2\le n\le95$, set

$$
D(s)=3(s-1)-\sigma(s).
$$

The following list gives $w_1,\ldots,w_{95}$, in order.

```text
  0   2   2   3   3   5   6   6   7   7   9   9   9  11  11  12  12  13  15
 15  16  16  18  17   2   3   3   3   3   3   3   3   3   3   4 -11 -12 -10
-10  -9  -9  -7  -7  -7  -7  -7  -7  -6  -7  -5  -5  -4  -4  -3  -3  -3  -3
 -3  -3  -3  -3  -3  -3  -3  -3  -3  -2  -2  -1  -1   1   0   1   1   1   1
  1   1   3   3   4   4   6   5 -10  -9  -9  -9  -9  -9  -9  -9  -9  -9  -8
```

Two finite checks suffice.

1. $w_i+w_j\le2D(i+j)$ for every $1\le i,j\le95$.
2. $\sum_{i=1}^n w_i>0$ for $2\le n\le95$. The smallest of these
   prefix sums is 2.

Put $j=\pi(i)$ in the first inequality and sum. The two copies of the
prefix sum agree because $\pi$ is a permutation. Dividing by two gives

$$
0<\sum_{i=1}^n w_i\le\sum_{i=1}^n D(i+\pi(i))=3n^2-S(\pi).
$$

So the score lies strictly between $n^2$ and $3n^2$ on the required
range. Only the integer multiplier 2 remains possible.

### Finding the weights

Minimize the assignment cost $D(i+j)$ on the $95\times95$ square by the
Hungarian algorithm. Its row and column potentials obey
$u_i+v_j\le D(i+j)$. Symmetry lets us add the transposed inequality and
take $w_i=u_i+v_i$. For this solution every relevant prefix sum happens
to be positive, which makes one set of weights suffice for every size.
Optimality of the potentials plays no role in the proof.

## Verification

From this folder with Lean 4.33.1 and Python 3

```sh
lake exe cache get
sh reproduce.sh
python3 check_assignment.py
```

- `DivisorAssignment.witness_score` checks the involution's score.
  `interval` proves the strict bounds for every permutation and
  `least_exception` gives the least size for any integral $m\ne2$.
  The formalization uses `Fin n` with both arguments shifted by one.
  Lean checks the cached divisor sums against `Nat.divisors`, all 9,025
  inequalities and all 94 prefix tests in the kernel.
- Python computes divisor sums by a sieve, regenerates the weights, checks
  the certificate directly, and verifies the four multiplicities above.
  No optimization library or external data is needed.

## Prior work and credit

Cloitre supplied the question. Ryan Propper and Robert Gerbicz extended
the table of counts for $m=2$.
[Sean A. Irvine’s jOEIS code](https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a073/A073110.java)
searches for the same fixed target. Searches on 28 December 2026 by the
identifier, author, permutation equation, multiplier 3 and witness size
found no earlier counterexample or least-size proof. Independent review
remains open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
example, certificate, formalization and checks.
