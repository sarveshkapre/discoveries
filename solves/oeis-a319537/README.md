# The last descent in A319537 is 301 to 146

[Eric Angelini and Rémy Sigrist’s A319537](https://oeis.org/A319537)
(22 September 2018, [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A319/A319537.seq))
asks for the lexicographically first sequence of distinct positive integers
whose values, in some order, are exactly the positions of the E's in its
own concatenated English names. Positions start at one.

**The sequence exists, and $a(n+1)>a(n)$ for every $n>28$.**
The cutoff is sharp. The last descent is $a(28)=301$ to $a(29)=146$.

The proof has two parts. Once all early choices point inside the text,
we can take E positions in order. To prove there is always another one,
we bound how many different numbers can have names with very few E's.

## Spelling convention

Follow [Sigrist’s program](https://oeis.org/A319537/a319537_1.pl.txt).
Read three-digit groups from the left, omit zero groups, omit “and”,
spaces and hyphens, and use thousand, million, billion and so on.
The program has a finite table of scale names. For an infinite statement
we allow **any continuation** in which the label for $1000^{k+2}$ has
at most $1000\cdot20^k$ letters for $k\ge0$. Every supplied label fits.
For example, the limit is 1,000 letters for “million” and 20,000 for
“billion”. No assumption is made about E's in these labels. Different
extensions can change later values while preserving the conclusion.

## 1. From predictions to a queue

For a proposed next term $x$, append its name. Reject $x$ if already
used, or if any chosen position (including $x$) now inside the text
carries a letter other than E. These are necessary conditions for every
infinite solution. The first 28 choices are

```text
5 11 80 4 7 9 22 24 29 32 41 300 51 58
75 79 86 95 101 107 109 116 118 120 127 128 140 301
```

At each step every smaller positive candidate fails the test. This
finite check alone would not justify the choices. We must extend them
indefinitely.

The text now has 311 letters. All 28 values are E positions already
in the text. The 36 unused E positions start with 146 and 149.
Keep them in a queue. Remove its head $x$, print the name of $x$,
then append the new E positions in order. All newly appended positions
exceed every old one. Thus the output strictly increases as long as
the queue runs.

After 172 such steps we reach term 200 with 3,740 letters printed and
429 positions waiting. The finite checks use only numbers below 2,000.

## 2. Bounding the exceptions

In a single group from 000 to 999, including the empty reading of 000,
the longest name has 24 letters. Exactly 20 groups have no E and 93 have
one. In particular at most 120 have at most one E.

Among all strings of $j$ groups, let $Z_j$ and $U_j$ count those with
zero and at most one E respectively, ignoring scale labels. These are
upper bounds on the actual exceptions because labels only add letters.
Splitting off the final group gives

$$
Z_{j+1}\le20Z_j,\qquad U_{j+1}\le20U_j+120Z_j.
$$

In the second bound we allow the empty-E case to be counted twice.
Starting at $j=2$ and inducting gives

$$
Z_{k+2}\le400\cdot20^k,\qquad U_{k+2}\le4800\cdot40^k.
$$

Every name below $1000^{k+2}$ has length at most $60\cdot20^k$.
Two groups cost at most $24+8+24$ letters. Adding one group costs
at most $24+1000\cdot20^k$, which fits the next bound.

## 3. Why the queue survives

In stage $k$, take $N=15000\cdot40^k$ steps. Start with at most
$10000\cdot1000^k$ letters printed and more than $Z_{k+2}$ positions
waiting. Both conditions hold for $k=0$ at term 200.

As long as the process runs, each chosen position is at most the length
already printed. Inductively that length stays below $1000^{k+2}$, since
even the full allowance is

$$
10000\cdot1000^k + 900000\cdot800^k < 1000^{k+2}.
$$

A step loses one position only for an E-free name. All steps use
distinct numbers. Thus even if every possible loss comes first,
the queue stays nonempty. In fact each step gains at least one
position, except that we must debit one for a name with at most one E
and another for a name with none. The queue at the end has at least

$$
N-U_{k+2}-Z_{k+2}
\ \ge\ 10200\cdot40^k-400\cdot20^k
\ >\ 400\cdot20^{k+1}.
$$

This gives the next stage's reserve. The length bound is also stronger
than the next starting condition. Induction proves indefinite continuation.

Each E eventually leaves the queue because only finitely many positions
are ahead of it and new ones enter at the back. Every selected value is
an E position. At any first disagreement after term 28, a smaller value
than the queue head would either repeat a choice or point to a non-E
already printed. Together with the finite exclusions this proves global
lexicographic minimality and identifies the increasing tail with A319537.

## Verification and scope

Run from this directory with Lean 4.33.1 and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_letters.py
```

- `LetterQueue.prefix_minimal` checks the finite exclusions.
  `initial_state` certifies the starting queue. `rare` proves the
  counting estimates, and `spelling` proves the word bounds from the
  scale convention. `never_empty` includes the finite transition to the
  first stage. `angelini_sigrist` proves strict increase of the queue
  output starting at term 29. The interpretation as the lexicographically
  first infinite solution is the argument above.
- The Python program reconstructs the choices from scratch and checks the
  entire [10,000-term table](https://oeis.org/A319537/b319537.txt) by
  its SHA-256, `4ac20545370c10d9c699e294e40a7ec4174a677ecb7563afc02484215172e51e`.
  It also checks the exact group counts and the queue at term 200.
  The formal proof uses the looser upper bounds it needs.

## Prior work and credit

Angelini and Sigrist supplied the question and the observed cutoff.
Sigrist provided the program and table. [A210415](https://oeis.org/A210415)
concerns the digit 1 in a decimal string. Its digit rule does not give
the English word counts. Searches on 28 December 2026 by identifier,
authors, letter positions and the monotonicity claim located no earlier
proof. Independent review remains open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
proof, formalization and independent check.
