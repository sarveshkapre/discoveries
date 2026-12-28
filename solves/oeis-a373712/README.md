# The fixed points of ternary digit relabeling

Rémy Sigrist’s [A373712](https://oeis.org/A373712) (August 4, 2024) minimizes a number over permutations of the three ternary digit names. One permutation is applied at every position. The result must retain the original width. Sigrist observed that the fixed points appear to be exactly Reinhard Zumkeller’s [A134025](https://oeis.org/A134025) (October 19, 2007), the integers with equally long ordinary and balanced ternary representations.

**The two sets coincide.** For positive $n$ of ternary width $k$, either condition is precisely $2n<3^k$. Both include zero.

## Why the midpoint decides both tests

A word starting with 2 can be made smaller by interchanging 1 and 2. A word starting with 1 can only be improved by a permutation fixing 1. Sending the leading digit to 0 loses a digit and sending it to 2 increases the number.

Besides the identity, just one permutation fixes 1. It interchanges 0 and 2, sending each digit $d$ to $2-d$. The original and relabeled words therefore add to the all-twos word $3^k-1$. The original is minimal exactly when $n\le(3^k-1)/2$. This threshold itself starts with 1.

For example, $13=111_3$ is fixed. The next number $14=112_3$ becomes $110_3=12$ and requires four balanced ternary positions.

In an ordinary word of width $k$, possibly padded, subtract 1 from each digit. This sends the digit alphabet to $-1,0,1$ and subtracts exactly $(3^k-1)/2$ from the value. Since the ordinary words fill $[0,3^k-1]$, their shifted versions fill precisely the balanced interval about zero. An ordinary $k$-digit number is at least $3^{k-1}$ and cannot fit in fewer than $k$ balanced positions. It fits in exactly $k$ if and only if it lies below the same threshold $3^k/2$.

## Verification

The [Lean proof](A373712.lean) uses the empty word for zero in both systems. Writing each zero with a single digit gives the same equality. `TernaryOrbits.represent` proves coverage of all natural numbers. `same_iff` gives the balanced threshold, `fixed_iff` the word result and `fixed_points` the equivalence between the numerical minimum and the two minimum widths.

Run from this directory with the pinned toolchain and Mathlib revision.

```sh
lake exe cache get
sh reproduce.sh
python3 check_orbits.py
```

The replay prints axiom dependencies and runs `leanchecker`. The separate checker enumerates all six permutations and converts independently to balanced ternary by carrying. It checked inputs 0 through 59,048. Passing the downloaded [Sigrist table](https://oeis.org/A373712/b373712.txt) and [Robert Israel table](https://oeis.org/A134025/b134025.txt) as arguments, in that order, matched 6,561 minima and 10,001 fixed points.

## Comparison and credit

The [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A373/A373712.seq) supplies a first-occurrence algorithm and states the empirical correspondence. The decimal analogue [A373696](https://oeis.org/A373696) identifies canonical digit patterns. Israel’s 2015 formula in [A134025](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A134/A134025.seq) enumerates balanced widths. The connection proved here uses the order-two stabilizer of the leading 1 in base three. Web, GitHub and DOI searches through December 28, 2026 found no earlier proof of the equivalence. Historical priority remains open to correction.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof, formalization, checks and exposition. Independent review is pending.

The original [pull request #188](https://github.com/sarveshkapre/discoveries/pull/188) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
