# The fixed points of Sigrist’s binary run permutation

**Exactly the base-four prefixes of $121212\ldots$, including the empty prefix.** The first values are $0,1,6,25,102,409,1638$. This proves the fixed-point conjecture in [A341910](https://oeis.org/A341910) for every nonnegative integer.

Let $R(x)$ count runs of equal binary digits, and let $W(x)$ count ones. Both statistics are zero at 0, as in the source tables. Sigrist takes the lexicographically earliest injection $a$ satisfying $W(a(x))=R(x)$. The number $25=11001_2$ is fixed and has three runs and three ones. Equal counts alone do not suffice. The number $12=1100_2$ has two of each, yet $a(12)=10$.

## Greedy matching is matching by rank

Write $G_i(t)$ for the number of integers below $t$ with $i$ runs. Write $H_j(t)$ for the analogous count with $j$ ones. Below $2^d$ both classes have size $\binom di$ at index $i$. Indeed, in a padded binary word, marking each change of bit from an initial zero gives an invertible encoding of the runs.

The greedy allocation matches the first member of a run class to the first member of the corresponding weight class, then the second to the second, and so on. Equal class sizes in every initial cube give a permutation. A smaller choice at the first point of disagreement would have been used already. Thus $x$ is fixed exactly when

$$R(x)=W(x)=i,\qquad G_i(x)=H_i(x).$$

## Why ties descend

Allow the indices to differ. Call $x$ a tie when $G_{R(x)}(x)=H_{W(x)}(x)$. Write $i=R(x)$, $j=W(x)$ and put

$$D(t,i,j)=G_i(t)-H_j(t),\qquad F(d,i,j)=\binom di-\binom dj.$$

For a positive word of length $d$, its bitwise complement $y=2^d-1-x$ loses the first run and has $d-j$ ones. Complementation reverses the order of the upper half. Subtracting the reflected suffix from the whole cube gives

$$D(x,i,j)=F(d,i,j)-D(y,i-1,d-j).$$

The cut normally reflects to $y+1$. It can be moved back to $y$ here because both counts include $y$ at the same step.

The important point is to control **unequal** indices. The [rank estimates](RankSeparation.lean) imply the following sign tests for a positive word with its actual indices.

| Condition | $i<j$ | $i>j$ |
|---|---|---|
| $d<i+j$ | positive | negative |
| $d\ge i+j+2$ | negative | positive |

When $i<j$ and $d=i+j+1$, the sign is also strictly negative if the word begins with 11.

Here is the induction using these tests. Every positive tie has $i\ge j$, with $d=i+j+1$ if the inequality is strict.

* For unequal indices only $d=i+j$ and $d=i+j+1$ remain. At $d=i+j$ the binomial difference vanishes. The complement would be a shorter tie with $i-1$ runs and $i$ ones, impossible by induction.
* At $d=i+j+1$ with $i<j$, the first bits must be 10. The complement has length $d-1$. Reflect once more. The two binomial differences cancel because their difference is $F(d-1,i,j)=0$. This yields a shorter tie with $i-2$ runs and $j-1$ ones, again impossible.

For a positive fixed point $i=j$. Its complement is a tie because $F(d,i,i)=0$. If the new indices were unequal, the complement would have length $(i-1)+(d-i)+1=d$. But its leading bit disappeared. Hence the complement is fixed and $i-1=d-i$.

It follows that a fixed point with $k+1$ runs has length $2k+1$ and is the complement of the fixed point with $k$ runs. Conversely, put $p_0=0$ and append 1 and 2 alternately in base four. Induction gives

$$p_{k+1}+p_k+1=2^{2k+1},\qquad p_k<2^{2k}.$$

Thus $p_{k+1}$ has the required length, and reflection gives equal ranks and $k+1$ runs and ones. This proves both directions.

## How to check the sign estimates

The estimates hold for arbitrary cuts $2^{d-1}\le t\le 2^d$, using $2^d-t$ in the reflection formula. The induction is on the **run index**. It tracks the two signs together with a bound on the error after reflection. For $a\ge b$ put

$$B(a,b)=\binom{a+b}{a}-\binom{a+b}{a+1}.$$

For $i<j$ the upper bounds are $D\le B(j,i)$ and $D\le 2B(j-1,i)$. For $i>j$ the lower bound is $-D\le B(i,j)$, strict for $j\ge2$. The diagonal uses its own bounds. These are proved together in `BinaryRanks.separation`.

The useful cancellation is $F(d,i,j)-F(d-1,i-1,d-j)=F(d-1,i,j)$ for positive indices with $j\le d$. In the low-index case `low_tail` bounds the second reflected term, with a shorter interval available for 11. In the high-index case `high_error` handles the nearly equal indices. At the closest boundary it needs the second upper bound above and the strict inequality $2B(a,b)<B(a,b+3)$ for $b+3\le a$. The proof of `B_double` uses Pascal addition and the fact that successive Catalan numbers have ratio less than four.

| Lean source | What it establishes |
|---|---|
| [RankBallot.lean](RankBallot.lean) | Binomial inequalities and the three-place bound |
| [RankCuts.lean](RankCuts.lean) | Digit statistics, cut reflection and finite class sizes |
| [RankSeparation.lean](RankSeparation.lean) | Simultaneous sign estimates for equal and unequal indices |
| [RankTies.lean](RankTies.lean) | The two-reflection argument, length constraint and all tied words with equal indices |
| [A341910.lean](A341910.lean) | Existence, bijectivity, lexicographic minimality, uniqueness and the fixed-point theorem |

## Reproduce

Run from this directory with Lean 4.33.1 and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_matching.py
```

The [runner](reproduce.sh) builds the five modules from source, audits the [twelve declarations](Check.lean) and replays every module with `leanchecker`. The conclusion `BinaryRanks.fixed` quantifies over every lexicographically earliest admissible injection. `BinaryRanks.first` proves that such an injection exists. Only the usual axioms `propext`, `Classical.choice` and `Quot.sound` occur in the reports.

The [Python check](check_matching.py) groups literal binary digits and scans for unused targets in both directions through $2^{19}-1$. It finds eleven fixed points and 54 other rank ties. To compare with the published tables, put [b341910.txt](https://oeis.org/A341910/b341910.txt), [b341911.txt](https://oeis.org/A341911/b341911.txt) and [b037481.txt](https://oeis.org/A037481/b037481.txt) together and pass their directory to `python3 check_matching.py`. All 17,385 rows matched the pinned hashes. No table enters the proof.

## Sources and attribution

Rémy Sigrist posed the conjecture on February 23, 2021 in [A341910](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A341/A341910.seq) and gives the inverse in [A341911](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A341/A341911.seq). Clark Kimberling introduced the proposed fixed set [A037481](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A037/A037481.seq). Sigrist supplied the forward and inverse tables and Vincenzo Librandi supplied the base-four table. [A298847](https://oeis.org/A298847) matches ones against zeros plus one and has a different fixed set.

Searches on December 28, 2026 for these identifiers, Sigrist, binary runs, weight, Gray order, rank matching and fixed points located the conjecture and generators. No earlier proof of this classification turned up. Historical priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the mathematical argument, Lean code and independent checks.
