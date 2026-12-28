# Sorted doubling reaches its first repeating block at term 15

Ethan Hulinsky’s [A333302](https://oeis.org/A333302) (March 14, 2020) starts at $a(1)=1$. Each step $D$ writes the digits of the previous term in decreasing order and doubles the resulting integer. Hulinsky observed a possible six-cycle of the first eight digits with one more zero each time. The [dated entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A333/A333302.seq) lists 24 terms and programs by Giovanni Resta and Michel Marcus.

For every $k\ge0$,

$$a(15+k)=10^{k+2} B_{k\bmod 6}.$$

| $i$ | $B_i$ | $D(B_i)$ |
|---:|---:|---:|
| 0 | 17508442 | 175088420 |
| 1 | 17508842 | 177508420 |
| 2 | 17750842 | 175508420 |
| 3 | 17550842 | 175108420 |
| 4 | 17510842 | 175084220 |
| 5 | 17508422 | 175084420 |

## Why these six computations suffice

Appending $j$ zeros before sorting appends exactly $j$ zeros to the sorted number. Doubling commutes with that scaling, so $D(10^j x)=10^j D(x)$ for positive $x$. Applying the stated rule from 1 gives $a(15)=1750844200$. The last column is ten times the next entry of the middle column, including the wrap from row 5 to row 0. This proves the formula by induction.

Each block has eight digits and ends in 2. Thus the suffix contains exactly $k+2$ trailing zeros, even when the block contains internal zeros. All six blocks differ, so a positive period must be a multiple of six. The first eight digits of $a(14)$ are 17528420. At index 14 plus any positive multiple of six they are 17508422. Hence 15 is the earliest possible onset for **any** period.

## Replay

[The Lean module](A333302.lean) uses Mathlib’s least-significant-first digits and ascending insertion sort. In written order this is the required descending sort. `SortedDoubling.formula` verifies the integer identity, `digits` the complete digit list, `same_front` the residue test and `periods` the exact characterization of start indices and positive periods. The finite computations use kernel reduction.

Run from this directory with the pinned toolchain and Mathlib revision.

```sh
lake exe cache get
sh reproduce.sh
python3 check_cycle.py
```

The replay prints the axiom dependencies and invokes `leanchecker`. The separate Python check sorts ordinary decimal strings, verifies each row and checks the orbit through index 1,000.

## Comparison and credit

[A057615](https://oeis.org/A057615) doubles before sorting in increasing order. Its eventual six-cycle has different terms. [A095197](https://oeis.org/A095197) reverses before doubling and already differs at index 8. The [RATS iteration](https://oeis.org/A004000) adds a reversal. These results do not imply the formula above. Searches through December 28, 2026 by identifier, block values, author and rule across the web, GitHub and DOI metadata located no earlier proof. This search leaves historical priority open to correction.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the argument, Lean formalization, checks and exposition. Independent review is pending.

The original [pull request #183](https://github.com/sarveshkapre/discoveries/pull/183) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
