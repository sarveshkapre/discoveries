# The first exceptional fixed point has 61 quaternary digits

[Rémy Sigrist’s A329101](https://oeis.org/A329101), dated 7 November 2019, is the lexicographically first injective sequence on the nonnegative integers for which the number of 2s in $a(n)$ equals the number of 1s in $n$, in base four. The proposed fixed set is [A001196](https://oeis.org/A001196), the numbers with all binary runs even. Pairing bits from the right shows that these are exactly the base-four words on 0 and 3, including zero.

Every proposed fixed point works. The converse fails at

```text
base 4   1100120013213101030203212331000230002312012010002103322012212
base 10  1669362045421948007169401533036994982
```

Call this integer $N$. For every $m\ge61$, $3\cdot4^m+N$ is another exception. Lean proves the witness and infinite family. The leastness of the witness is checked by a separate exact search.

## Why the witness works

Write $w_d(x)$ for the number of digits $d$ in $x$. Let $R_d(k,x)$ count integers $0\le y<x$ with $w_d(y)=k$. Each class is infinite, since we can append zeros to any positive representative.

When the input has $k$ ones, the earliest unused output is the member of the $k$-twos class at zero-based rank $R_1(k,x)$. Other classes never use that output. This produces an injection and every smaller choice from the same class is already taken. Thus the fixed-point condition is exactly

$$
w_1(x)=w_2(x)=k,\qquad R_1(k,x)=R_2(k,x).
$$

For $N$ both counts are 15. Both ranks are

```text
197326667237445787348230920048687417
```

### A single-integer certificate

For a radix $B>x$, encode all the counts below $x$ as

$$
P_d(x)=\sum_{y<x}B^{w_d(y)}.
$$

No coefficient can reach $B$. For a concrete extraction proof, terms of weight below $k\ge1$ contribute at most $xB^{k-1}<B^k$, and all terms of weight above $k$ are multiples of $B^{k+1}$. Consequently $\lfloor P_d(x)/B^k\rfloor\bmod B=R_d(k,x)$.

Starting at zero, read the digits from the left. On appending $r$, replace the weight by $w_d(x)+[r=d]$ and update the packed value by

$$
P_d(4x+r)=(B+3)P_d(x)+B^{w_d(x)}\sum_{0\le i<r} B^{[i=d]} .
$$

Indeed, every complete four-element block has three unchanged weights and one increased weight. The last incomplete block has just the digits $i<r$. The Lean certificate uses $B=4^{61}$ and exactly 61 such updates for each digit.

For words on 0 and 3 the weight stays zero and the update is independent of $d\in\{1,2\}$. Setting $B=0$ with $0^0=1$ counts the zero-weight class and proves inclusion. Finally the ranks below $3\cdot4^m$ agree for the two labels, by the same update with large radix. The next $N$ numbers simply prefix a 3 to the zero-padded $m$-digit words below $N$. This preserves the counts and adds identical rank offsets. Hence the infinite family.

## Independent search for the first exception

[check_ranks.py](check_ranks.py) uses binomial coefficients. For length $s$ there are $C(s,k)=\binom sk3^{s-k}$ completions with $k$ prescribed occurrences of one digit, or zero for an impossible budget.

At each prefix store the positions remaining, the two remaining occurrence budgets and the difference $g$ of the starting ranks of the two completion blocks. If their respective sizes are $A,B$, possible ranks are in $[g,g+A)$ and $[0,B)$ after subtracting a common offset. Empty or disjoint intervals can be discarded. For each digit in increasing order, adjust both budgets, recurse and then add the difference of that digit’s two block sizes to $g$ before trying the next digit. At depth zero the intervals intersect exactly for equal ranks. Memoization reuses identical suffix problems.

Padding to 61 digits covers every smaller integer. Searching equal budgets 1 through 30 covers every possible exception, since the zero class is the proposed family. The least surviving word is the one displayed above. The check also reproduces all 4,096 entries of [Sigrist’s table](https://oeis.org/A329101/b329101.txt) by digest.

## Verification and attribution

```sh
lake exe cache get
sh reproduce.sh
python3 check_ranks.py
```

[A329101.lean](A329101.lean) proves `Quaternary.admissible`, `earliest` and `fixed_iff` from the digit definition. `extract` and `ranks` certify the arithmetic by kernel reduction. `included`, `counterexample` and `infinitely_many` settle the fixed-set question. The script prints axiom dependencies and replays the module. The independent search uses Python 3.9 or later.

The [pinned question](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A329/A329101.seq) gives the conjecture. [A329180](https://oeis.org/A329180) is the inverse. Searches by identifiers, fixed-point description and witness on 28 December 2026 found no earlier disproof. Independent review pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
