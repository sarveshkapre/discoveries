# Why all the ladder counts are squares

[R. H. Hardin’s A217022](https://oeis.org/A217022) (24 September 2012)
counts assignments of one horizontal or vertical unit move to every site
of a two-by-$n$ board. A destination may receive at most two arrivals.
The source and destination roles of a site are independent. This reading
of pressure two gives 121 moves on the three-column board, where allowing
three arrivals would give 144.

Write $a_n$ for the number of assignments, including $a_0=1$ for the empty
board. Then

$$
 a_n=b_n^2,\qquad b_0=b_1=1,\quad b_2=4,\qquad
 b_{n+3}=3b_{n+2}-b_n.
$$

The roots are precisely [A052545](https://oeis.org/A052545).
This proves Colin Barker’s 2018 square prediction and generating function,
as well as the empirical recurrence in the [source record](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A217/A217022.seq).

## One color at a time

Give the cells a checkerboard coloring. Every move changes color, so the
two source colors compete for disjoint sets of destinations. In each
column exactly one source and one target have the designated colors.

For one source color, record left, vertical or right as 0, 1 or 2. A letter
$d_i$ at column $i$ sends its source to column $i+d_i-1$. The two boundary
conditions forbid initial 0 and final 2. Three arrivals at a common cell
can only come from its column and the two adjacent columns, in the order
**2, 1, 0**. Conversely, any such factor creates three arrivals.

Thus a pair of independently chosen boundary-respecting words avoiding 210
gives exactly one legal movement. This also explains why the color counts
agree even when $n$ is odd.

## Counting the words

Let $F_n$ count words avoiding 210 with the right boundary imposed, but
with the first letter unrestricted. Among these, let $b_n$ forbid initial
0 and $P_n$ forbid the prefix 10. All three counts are one at length zero.
Split by first letter.

* $F_{n+1}=F_n+b_{n+1}$. Deleting an initial 0 leaves a free suffix.
* $P_{n+1}=b_{n+1}+b_n$. Prefix 0 leaves a free suffix, prefix 1 requires
  a suffix counted by $b_n$, and prefix 2 contributes equally to both
  length-$(n+1)$ counts.
* $b_{n+2}=F_{n+1}+P_{n+1}$. Prefix 1 imposes no new restriction. Prefix
  2 forbids a suffix starting with 10. Here the suffix is nonempty.

Elimination gives the cubic recurrence. Squaring and substituting it four
times gives

$$
 a_{n+6}=9a_{n+5}-3a_{n+4}-25a_{n+3}+9a_{n+2}+3a_{n+1}-a_n.
$$

Remove the empty board. Multiplying the series by the denominator leaves
exactly the numerator below.

$$
 \sum_{n\ge1}a_n x^n=
 \frac{x(1+7x-20x^2+8x^3+2x^4-x^5)}
 {(1-9x+6x^2-x^3)(1-3x^2-x^3)}.
$$

## Comparison and verification

The INRIA entry A052545 records the cubic series in 2000. Its interpretation
by movements is the step proved here. [Fischer’s implementation](https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a217/A217022.java)
marks the proposed generating function as conjectural. [A217028](https://oeis.org/A217028)
gives the broader table.

[A231997](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A231/A231997.seq) identifies its third column with a shift of A217022. [Adrian Perez Fontelles](https://github.com/astrafala/Conjectures/blob/claude/code-setup-guidance-xit8fk/papers/04501-05000/04802-PROOF.pdf) reported a recurrence for this column in September 2026. With the recorded identification and initial terms, the recurrence implies the square formula. The direct movement bijection is verified here. Priority of the formula remains uncertain.

[A217022.lean](A217022.lean) starts with functions on actual cells.
`Ladder.square` proves the bijection in cardinal form. `Ladder.initial`,
`Ladder.side_step` and `Ladder.recurrence` establish both recurrences.
`Ladder.series` is the formal power series identity with denominator cleared.
The head/tail summation and coefficient extraction adapt devices from
[PR #243](https://github.com/sarveshkapre/discoveries/pull/243) and
[PR #193](https://github.com/sarveshkapre/discoveries/pull/193).

```sh
lake exe cache get
sh reproduce.sh
python3 check_ladder.py
```

The five declarations replay with only `propext`, `Classical.choice` and
`Quot.sound`. The Python program independently assigns destinations on
boards of lengths 0 through 7, checks the numerator and compares a digest
of [Hardin’s 210 values](https://oeis.org/A217022/b217022.txt).
Only the two-row case is claimed.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof,
formalization and checks. Independent review pending.
