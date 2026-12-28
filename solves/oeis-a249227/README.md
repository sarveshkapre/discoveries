# Two extensions of every valid ternary word

R. H. Hardin gave an empirical recurrence in
[OEIS A249227](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A249/A249227.seq) on October 23, 2014.
For $n\ge1$, take words of length $n+5$ over $\{0,1,2\}$. In every
six consecutive positions, twice the sum of any two distinct positions
must differ from the sum of the remaining four. Entries at distinct
positions may have equal values. The number of such words is

$$a(n)=3^5\,2^n.$$

Thus $a(1)=486$ and $a(n)=2a(n-1)$ for all $n\ge2$.
This settles column 2 of [A249233](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A249/A249233.seq).

## Why one letter is forbidden

Write $S$ for the sum of a six-letter window and $P$ for a pair sum.
The forbidden equality $2P=S-P$ is equivalent to $S=3P$. In particular
a forbidden window has sum divisible by three. The converse uses the
three-letter alphabet.

- If $S=0$ or $12$, the six letters coincide and any pair works.
- If $S=3$, a 1 occurs by parity and a 0 occurs because the sum is less than six. The pair has sum one.
- If $S=9$, replace each letter $d$ by $2-d$ to obtain the preceding case. This transformation preserves the equality.
- If $S=6$, either a 0 and a 2 both occur, or all letters equal 1 because the average is 1. In either case we can choose two positions of sum two.

With any five letters fixed, exactly one choice of the sixth makes $S$
divisible by three. Start with any of $3^5$ words of length five and
prepend $n$ letters. Each step introduces exactly one new window and has
two choices. Deleting the first letter uniquely recovers the shorter word,
so multiplication counts every admissible word once.

## Verification

`TernaryWindows.good_iff` checks the local equivalence on the 729 possible
windows by kernel reduction. `recurrence` splits the cardinality of the
actual word subtype at the first letter, and `closed_form` proves the
formula including the auxiliary value at $n=0$. The elementary argument
above explains the finite check. From this directory run

```sh
lake exe cache get
sh reproduce.sh
python3 check_pairs.py
```

The replay uses Lean 4.33.1, the pinned Mathlib, `#print axioms` and
`leanchecker`. The independent Python check takes all 15 pairs against
their four-position complements, then enumerates all words for $1\le n\le6$.

## Scope and attribution

Hardin recorded the conjecture in both OEIS entries. The other alphabet
sizes in the table are outside this claim. [Cassaigne, Currie, Schaeffer
and Shallit (2011)](https://arxiv.org/abs/1106.5204) study equal sums of
three adjacent blocks of equal length. Here a pair can occupy arbitrary
positions and the complementary set has four members. A later comparison on December 28, 2026 supersedes the original search conclusion. Quantavane had verified this formula with a separate Python transfer check. Perez Fontelles also treated this sequence.

[Quantavane certificate](https://github.com/arhancanli/quantavane-oeis-lean/blob/5573cabb213be256f91bccd977ad554f3db77e60/entries/stage7/F9b/QVOEIS/A249227.lean) · [Perez Fontelles on A249227](https://github.com/astrafala/Conjectures/blob/main/papers/12501-13000/12738-PROOF.pdf)

Priority remains open to review.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof,
adapted the tuple split used in [PR #156](https://github.com/sarveshkapre/discoveries/pull/156),
wrote the code and exposition, and ran the checks.

The original [pull request #163](https://github.com/sarveshkapre/discoveries/pull/163) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
