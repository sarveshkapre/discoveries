# Sixteen additions per decimal decade

In [A327451](https://oeis.org/A327451), start with 1, 2. If the previous two terms have no common decimal digit, append their sum. Otherwise append the least unused positive integer. Only the second rule requires a new value.

Hans Havermann predicted a repeating table of 16 additions. It holds at every scale. From indices 108 through 999 the 16 pairs are exactly those in the first column of his table. For each $k\ge0$, put $B=10^{k+2}$ and $c=2k+4$. The following are **all** the additions at indices $10B\le n<100B$. For example, at $k=0$ the first one is $998+1000=1998$ at index 1013.

| Index $n$ | Value | Index $n$ | Value |
| --- | --- | --- | --- |
| $10B+c+9$ | $20B-2$ | $40B+c+8$ | $120B-2$ |
| $20B+c+3$ | $40B-1$ | $50B+c+9$ | $100B-1$ |
| $20B+c+4$ | $60B-1$ | $50B+c+10$ | $150B-1$ |
| $20B+c+6$ | $80B$ | $60B+c+10$ | $120B-2$ |
| $30B+c+5$ | $60B-1$ | $60B+c+11$ | $180B-2$ |
| $30B+c+6$ | $90B-1$ | $70B+c+12$ | $140B-1$ |
| $30B+c+8$ | $120B$ | $70B+c+13$ | $210B-1$ |
| $40B+c+7$ | $80B-2$ | $80B+c+13$ | $160B$ |

The values $60B-1$ and $120B-2$ each occur twice. Counting both appearances as new values would put the next decade two positions too early.

## Why the pattern repeats

Immediately before index $10B+c+9$, the previous two terms are $10B-2,10B$. All positive integers through $10B$ have occurred. The only larger ones seen are

$$
12B-2,\quad 12B,\quad 14B-1,\quad 15B-1,\quad 16B,\quad 18B-2,\quad 21B-1.
$$

At $B=100$ a direct kernel computation reaches precisely this state. It uses 1,057 elementary operations for indices 3 through 1012, including 47 advances past earlier values. It checks the end of the first 43 additions at $(107,239)$ and all 16 exceptional pairs.

Here is the transition argument. Record the last two terms, a cutoff below which everything has been seen, and the sorted list of larger used values. Start by inserting the sum $20B-2$ in the list. It shares a digit with $10B$ and with $10B+1$. The rule therefore emits all integers from $10B+1$ through $12B-3$ in order, since they have leading digit 1. Skip $12B-2$ because it was already used, emit $12B-1$, skip $12B$, and continue. This compresses a stretch of unbounded length to a few comparisons.

The [Lean certificate](A327451.lean) gives the complete transition list in `part0` through `part6`. Each `march` checks the two comparisons at entry, the common leading digit throughout the run, the absence of intervening used values, and the exact change in the clock. Near a boundary the digit set of $uB+j$ agrees with that of $100u+j$ for $0\le j\le9$, and the same holds for $uB-j$ with $1\le j\le9$ and $u>1$. Only the number of middle zeros or nines changes. This proves every boundary comparison for all $k$.

The resulting state has the same description with $10B$ in place of $B$. The next index is $100B+c+11$, giving the increment of two in $c$. The final stretch up to that cut contains no addition after $100B-1$. Induction therefore also gives the result on the exact power-of-ten intervals. In particular the indices with an addition have density zero.

## Attribution and checks

Éric Angelini proposed the sequence on SeqFans on September 13, 2019. N. J. A. Sloane entered it on September 22. Havermann gave the observed table that day. [Pinned OEIS entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A327/A327451.seq) · [Lars Blomberg’s terms](https://oeis.org/A327451/b327451.txt).

Public searches by identifier, rule and table values, including GitHub files, commits, research catalogs and DOI metadata, found no earlier proof of the full pattern. Historical priority is unconfirmed. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the argument, formalized it, checked the data and prepared this submission. Independent review is pending.

From this directory run

```sh
lake exe cache get
sh reproduce.sh
python3 check_events.py
```

In namespace `DecimalRuns`, `follows` constructs an instance of the original recursion. `first_sixteen`, `decade` and `pattern` prove the exceptional table, the state transition and the exact event equivalence. `sixteen` checks length and strict order of indices. The kernel checks use only standard axioms. The density observation above follows by summing the counts.

The Python check uses ordinary decimal strings and a set of all previously seen terms. It compares a SHA-256 digest of the 10,000 indexed rows, formatted as `index value` followed by a newline, and checks every event from 108 through 999,999. It does not use the compressed transitions.

The original [pull request #181](https://github.com/sarveshkapre/discoveries/pull/181) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
