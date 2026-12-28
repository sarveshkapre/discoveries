# Unequal neighbours on a binary strip

[R. H. Hardin’s A318062](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A318/A318062.seq), dated August 15, 2018, counts binary $n\times2$ arrays with top left entry zero. Each cell must differ from exactly 1, 2, 3 or 4 of its horizontal, vertical or antidiagonal neighbours. This is also [column 2 of A318068](https://oeis.org/A318068).

The count starts $1,5,18,67$ at $n=1,2,3,4$. The empirical recurrence holds throughout its natural range.

$$
a_n=3a_{n-1}+3a_{n-2}-a_{n-3}-a_{n-4}\qquad(n\ge5).
$$

## A proof by runs

Read the rows from left to right, beginning at the top. Consecutive positions are horizontal neighbours or the right cell of one row and the left cell of the next, an antidiagonal pair. Positions two apart are vertical neighbours. This accounts for every edge exactly once. Each cell has at most four neighbours, so it suffices to have one different bit within distance two.

The word must have at least two runs. Its first and last runs have length at most two, since the endpoints need a different bit. An interior run may have length at most four, since the middle of five equal bits cannot reach a different bit. These bounds also suffice. Each bit can reach a boundary of its run and cross it within two steps.

The first bit fixes the alternating run colours. Counting by word length $t$, the two end runs and the list of interior runs give

$$
F(t)=\frac{(t+t^2)^2}{1-t-t^2-t^3-t^4}.
$$

Taking the even part and writing $z=t^2$ gives

$$
\sum_{n\ge1}a_nz^n=\frac{F(t)+F(-t)}2
=\frac{z+2z^2-z^4}{1-3z-3z^2+z^3+z^4}.
$$

Coefficient comparison gives the starting values and the recurrence.

## An independent proof in Lean

[The formalization](A318062.lean) counts functions from the rows to pairs of Booleans. `validRow` inspects the original neighbours, with `none` at the two ends and no wraparound. There are four cases for the last row of a partial array.

| Last row | What must the next row do? |
|---|---|
| Mixed | Nothing, since its two bits already differ |
| Constant, both cells need help | Start with the opposite bit |
| Constant, only the right cell needs help | Contain the opposite bit |
| Constant, both satisfied | No restriction |

If the right cell has an unequal neighbour above, the left cell does too. This rules out a fifth case. The bottom counts in this order are $(1,0,0,1)^T$. Enumerating each possible next row gives the linear map

$$
(u,a,b,c)\longmapsto(2u+b+c,\ u+c,\ 2u+c,\ 2u+a+c).
$$

Lean checks this map against all adjacent row choices and proves the order-four recurrence for the four continuation counts by induction. Fixing the top left bit then adds the first two counts.

## Reproduce

Run from this directory with elan and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_runs.py
```

Lean 4.33.1 with [pinned Mathlib](lakefile.toml) checks `UnequalStrip.initial` and `UnequalStrip.recurrence`. The script prints their axioms and replays the module with `leanchecker`. Both reports list only `propext`, `Classical.choice` and `Quot.sound`. The [Python check](check_runs.py) compares the grid and run tests on every candidate through height seven, giving `[1, 5, 18, 67, 249, 925, 3437]`.

## Credit and scope

Hardin supplied the [question](https://oeis.org/A318062), table and empirical recurrence. This submission concerns width two. A later comparison on December 28, 2026 supersedes the original search conclusion. Quantavane gave the recurrence with a separate transfer calculation. Perez Fontelles also treated this array. The present Lean proof works from the grid definition.

[Quantavane certificate](https://github.com/arhancanli/quantavane-oeis-lean/blob/5573cabb213be256f91bccd977ad554f3db77e60/entries/stage7/F2/QVOEIS/A318062.lean) · [Perez Fontelles on A318062](https://github.com/astrafala/Conjectures/blob/main/papers/12001-12500/12218-PROOF.pdf)

Priority and statement alignment await independent review.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the arguments, wrote the Lean and Python files and ran the checks. The row-splitting argument adapts the one in [the earlier ternary submission](https://github.com/sarveshkapre/discoveries/pull/156). The proofs build independently. The package contains original code. OEIS and Mathlib retain their upstream licenses.

The original [pull request #158](https://github.com/sarveshkapre/discoveries/pull/158) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
