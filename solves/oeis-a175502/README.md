# Quet's greedy divisor pairs form a permutation

Leroy Quet asked on 31 May 2010 whether [A175502](https://oeis.org/A175502)
visits every positive integer ([source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A175/A175502.seq)).
Start with 1 and append the least unused positive integer that creates
a new **unordered** pair of adjacent divisor counts. A pair of equal
counts is allowed once.

**Theorem.** The rule defines a unique infinite sequence and each positive
integer $m$ occurs exactly once, by the one-based position

$$4(m-1)^2+3.$$

The bound is an upper estimate. No claim of optimality is made.

## Why there is always another step

Call the divisor count of a number its color. If the largest color so far
is $r$, then $2^r$ has color $r+1$. It is unused and no previous edge
has touched that color. The legal set is therefore nonempty, and its
least positive element is unique.

## Why no integer can be missed

The rest works for *any* coloring for which the walk continues. Fix a prefix
of length $L\ge3$ missing $m$. Form a set $S$ by collecting the colors
immediately before and after each entry smaller than $m$. All entries
are distinct, so $|S|\le 2(m-1)$.

First observe that every occurrence of the color of $m$ in this prefix
must use a smaller integer. This holds for the seed because the prefix
misses $m$. At any later occurrence, substituting $m$ would have made
exactly the same pair and $m$ was available. Greediness gives the claim.

Now consider each position except the last.

* If $m$ was legal next, the actual next choice was smaller. The current
  color is therefore in $S$.
* If $m$ was illegal, an earlier edge already joined the current color
  to the color of $m$. That endpoint was a smaller integer by the observation,
  so the current color again belongs to $S$. Either orientation works.

Consequently the first $L-2$ edges have both endpoints in $S$. They are
distinct even when recorded as ordered pairs, so

$$L-2\le |S|^2\le4(m-1)^2.$$

Taking $L=4(m-1)^2+3$ gives a contradiction. This proves coverage.
The unused-integer condition gives uniqueness.

## Verification

From this directory with elan and Python 3, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_pairs.py
```

[Lean](A175502.lean) uses zero-based positions. `GreedyPairs.construction`
and `unique` establish totality and uniqueness, `deadline` proves the
general color bound and `permutation` proves the requested result.
The formal neighborhood may also include the successor just beyond the
prefix and the first entry itself when taking its predecessor. These
extra colors still fit the same two-per-entry bound.

The independent check sieves divisor counts through seven million and
keeps the smallest available candidate of each color. Every selected term
lies within the sieve, so larger labels cannot affect these choices.
It reproduces all 1,000 terms of
[Ivan Neretin's table](https://oeis.org/A175502/b175502.txt) by digest
and checks all 999 unordered edges.

## Attribution and scope

Quet's [A175500](https://oeis.org/A175500) concerns ordered pairs, which
permit reusing an edge in reverse. Its permutation assertion does not imply
the claim for this different greedy walk. [A175503](https://oeis.org/A175503)
records the colors of A175502. Searches on 28 December 2026 by identifiers,
author and unordered divisor-pair rule found no earlier proof of this
permutation claim. Independent review is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the argument,
formalization, independent check and exposition.

The original [pull request #205](https://github.com/sarveshkapre/discoveries/pull/205) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
