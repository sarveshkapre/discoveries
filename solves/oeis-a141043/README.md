# Counting words that increase at distances two and three

[Shravas Rao’s A141043](https://oeis.org/A141043) (30 July 2008) asks for words of length $n$ on $\{1,\ldots,n\}$ in which $x_i>x_{i-2}$ for $i\ge3$ and $x_i>x_{i-3}$ for $i\ge4$. The nine examples at $n=3$ fix the left boundary. Paul Barry proposed a sum on 2 December 2008.

Let $W(n,m)$ be the count when the alphabet has size $m$. For all $n,m\ge0$,

$$
W(n,m)=\sum_{r=0}^n\binom{n-r}{r}\binom{m+r}{n}.
$$

For $m=n$ put $k=n-r$. This gives Barry’s $\sum_{k=0}^n\binom{k}{n-k}\binom{2n-k}{n}$, with no adjustment to the offset.

## Why the two factors multiply

Every distance at least two is a sum of twos and threes, so letters at any such distance are strictly ordered. Mark each adjacent weak descent $x_i\ge x_{i+1}$. Two marks cannot overlap, since three weakly decreasing letters violate the distance-two rule. Treat every marked pair as one block and each remaining letter as a singleton.

All letters of a block are strictly smaller than every letter of a later block. For letters across a boundary at distance one, this follows because that boundary is unmarked. For all other cross-block comparisons it follows from the distance rule. Conversely, these block conditions imply the original inequalities and recover exactly the chosen marks.

With $r$ pairs there are $n-r$ blocks. Choose the $r$ paired blocks, then reverse their entries internally. This gives a nondecreasing word, strict across every block boundary. Add to each letter the number of internal pair boundaries crossed before reaching it. The resulting $n$ letters are strictly increasing in $[1,m+r]$. Subtracting the same offsets from any such choice recovers a nondecreasing word with strict block boundaries, first letter at least one and last letter at most $m$. Reversing the pairs back completes the bijection. The empty word contributes one.

## How the Lean proof counts

[The formalization](A141043.lean) uses reversed lists and counts by the last block. `SpacedWords.mem_words` proves that the finite set consists of exactly the words of the specified length satisfying the two local inequalities and the positive alphabet bound. No unrestricted ordering is assumed.

A final singleton $j+1$ leaves alphabet size $j$. A final pair $(j+1,i+1)$ with $0\le i\le j$ leaves alphabet size $i$. Thus `SpacedWords.recurrence` proves

$$
W(n+2,m)=\sum_{j<m} W(n+1,j)+\sum_{j<m}\sum_{i\le j} W(n,i).
$$

The base counts are $1$ and $m$. Summing a binomial term once for a singleton and twice for a pair uses the hockey-stick identity. At fixed total pair count, Pascal’s identity combines the two choices for the final block. `SpacedWords.count` proves the general formula and `SpacedWords.full` the original diagonal sum.

## Comparison and attribution

The [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A141/A141043.seq) cites the 2001 Romanian Informatics Olympiad and already supplies a C recurrence consistent with this last-block count. The recurrence and the proposed diagonal expression both predate this submission. The [Olympiad archive](https://infoarena.ro/downloads?revision=149) did not identify a proof of Barry’s later formula. The [FXT example](https://github.com/yjmwxwx/stm32asm/blob/ec463003f58a93d5e8c46290244fe0dd468d9bfd/linux/库/fxt/demo/comb/mixedradix-restrpref-demo.cc) tests the two distances directly. [Frostbyrne’s feasibility analysis](https://github.com/Frostbyrne/oeis-extend/blob/493d4fe81797516f18acb1b078f59890df27e1ed/data/wave1.json) reports checking the 17 terms and outlines a last-three-letter algorithm. These finite checks do not establish the sum for arbitrary length.

Searches on 28 December 2026 by A-number, initial values, the authors, Romanian competition terms and the binomial expression found no earlier proof of the stated identity. This is a search result, with historical priority and independent review still open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof, Lean formalization and reproducibility checks.

## Reproduce

Run from this directory using the pinned Lean toolchain and Mathlib revision.

```sh
lake exe cache get
sh reproduce.sh
python3 check_words.py
```

The script compiles the proof, reports the axioms of the four named targets and replays the module through `leanchecker`. [The Python check](check_words.py) remembers only the last three letters and tests each new letter directly, as in the earlier computational approach. It matches all 17 listed terms and checks 666 pairs $0\le n\le36$, $0\le m\le17$, including empty alphabets and impossible lengths.

The original [pull request #206](https://github.com/sarveshkapre/discoveries/pull/206) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
