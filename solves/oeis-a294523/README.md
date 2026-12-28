# Why the parity walk ends at 1, 2, or the pair 5 and 6

In [A294523](https://oeis.org/A294523), Rémy Sigrist asks about the
lexicographically first sequence $a$ of positive integers for which the parities
of $a(n),a^2(n),\ldots,a^k(n)$ spell the $k$ bits after the leading 1 of $n$.
Powers of $a$ denote iteration. The [entry dated 1 November 2017](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A294/A294523.seq)
predicts the following complete classification and a reflection law.

| Starting index | Eventual cycle |
| --- | --- |
| $2^j-1$ with $j>0$ | $1$ |
| $2^j$ with $j>0$ | $2$ |
| Every other positive integer | $5\leftrightarrow6$ |

All three cases hold. If $R$ reverses each dyadic block as in
[A054429](https://oeis.org/A054429), then $R(a(n))=a(R(n))$ whenever $a(n)>2$.

## Why the earliest sequence exists

Write each positive integer as a word $w$ by deleting its leading 1.
Its parity is the final bit of $w$, with parity 1 for the empty word.
Call the list of $k$ parities beginning at $v$ and proceeding along a walk
the trace of length $k$ from $v$. For validity, the trace of length $|w|$
from the **destination** of $w$ must equal $w$.

Start with the empty word fixed. Process the remaining words in order of
length. For $w=bs$ of length $k$, use the shortest already processed
word of length strictly below $k$ whose trace of length $k$ is $w$.
If none exists, use $sb$, the left rotation. In particular length never increases.

Here is why this choice works, including when the rotation points to another
word of the same level.

1. For any valid walk, if a nonempty destination $v$ has length $j\le k$,
   the first bit of $w$ must be the last bit of $v$. The next $j-1$ bits
   must be the first $j-1$ bits of $v$, by validity at $v$. Thus at any
   fixed eligible length there is at most one choice. At length $k$ it is $sb$.
2. The construction is valid. Prove agreement of the first $r$ requested
   bits simultaneously at all words of length at least $r$, by induction on $r$.
   For a shorter destination the entire trace was checked at selection, and it
   stays in completed levels. For a rotation the first parity is $b$ and the
   other $r-1$ parities are the prefix of $s$ by induction at $sb$.
3. At a first disagreement, a competing valid walk agrees on all shorter
   words. A destination there would have precisely the trace already tested,
   because the constructed walk never leaves those levels. A destination of
   the same length as the chosen one is uniquely determined by step 1.
   A longer destination is numerically larger. This proves lexicographic
   minimality even among walks that might increase word length.

## The shortest point of an orbit

The empty word and the one-bit word 0 are fixed. All words consisting only
of ones go straight to the empty word, and nonempty all-zero words go to 0.
A word containing both bits must go to another such word, since every trace
from a constant word is constant. The two mixed words of length two therefore
rotate into one another. Their values are $101_2=5$ and $110_2=6$.

Choose an orbit point of minimum length in any mixed orbit. From there on
every move is a rotation. Its first and last bits must differ. Otherwise
the tail $s$ alone would be a shorter valid destination for $bs$,
since its parity would be $b$ and its following trace would be $s$.
This applies again at every subsequent point, so the parities alternate.
But the two-cycle already produces either alternating trace. Minimality of
the construction forces the next word to have length at most two.
This proves the table and excludes all other cycles and infinite transients.

## Reflection

Reversing a dyadic block complements all bits of the word. On mixed words,
assume by induction that reflection commutes with the walk at shorter lengths.
Every shorter matching destination is mixed. Reflecting it complements its
whole trace, since all subsequent points remain shorter and mixed.
Reflection is an involution, so the minimum destination length is unchanged.
The forced bits give reflected destinations at that length. If no shorter
choice works, rotation also commutes with reflection. The condition
$a(n)>2$ ensures we are in the mixed case.

## Reproduction and attribution

From this directory run

```sh
lake exe cache get
sh reproduce.sh
python3 check_walk.py
```

[Lean](A294523.lean) uses the bijection between words and positive integers.
See `ParityWalk.represent`, `unique`, `bounds` and `parity` for this encoding,
`first` and `unique_first` for the extremal property, `classification` and
`pair_step` for the orbits, and `mirror_value` and `reflection` for the
symmetry. The replay checks axioms and replays the module with `leanchecker`.

Sigrist supplied the observations, a [PARI search](https://oeis.org/A294523/a294523.gp.txt)
and the [8,192-term table](https://oeis.org/A294523/b294523.txt). The integer
implementation here indexes traces by level. It matches that table by digest
and separately checks validity, cycles and reflection through 131,071.
The proof does not assume that a finite search always extends.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof,
formalization and checks. Searches on 28 December 2026 found no prior proof
of the classification or reflection law. Independent review is pending.
