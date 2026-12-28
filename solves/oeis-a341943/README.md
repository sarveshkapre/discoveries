# Which binary words equal their reflected run ends?

Rémy Sigrist defined [A341915](https://oeis.org/A341915) on February 23, 2021. Read the binary expansion of a positive integer from the left. If its successive run lengths are $r_1,\ldots,r_w$, put a one at bit $r_1+\cdots+r_j-1$ for each $j$, numbering output bits from the right starting at zero. Zero maps to zero.

The next day Sigrist proposed two recurrences for the [fixed points](https://oeis.org/A341943). **The positive fixed words, read from the left, are exactly**

$$1(011)^k,\qquad (110)^{k+1}\qquad(k\ge0).$$

Powers of strings denote repetition. In increasing order, after the exceptional zero, this gives $1,6,11,54,91,438,\ldots$.

## Index convention

The [entry snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A341/A341943.seq) gives offset 1 and includes zero in the data, yet its formulas start with $a(1)=1,a(2)=6$. These are the first two **positive** fixed points. Write $f(0)=0$ and let $f(j)$ be the $j$th positive fixed point for $j\ge1$. Then

$$f(2k+3)=8f(2k+1)+3,\qquad f(2k+4)=8f(2k+2)+6\quad(k\ge0).$$

With the printed offset, the full table instead has term $f(j-1)$ at index $j\ge1$.

## Proof

Write the input as $x_m\cdots x_0$ with $x_m=1$. Use addition modulo two throughout the bit equations. The last column always ends a run. At any earlier column $i$ counted from the left, a run ends exactly when the two adjacent bits differ. Thus the fixed point condition is

$$x_i=x_{m-i}+x_{m-i-1}\qquad (0\le i<m).$$

If $m=0$ we have the singleton word 1. Otherwise the equations at $0$ and $m-1$ give $x_0=1+x_{m-1}$ and $x_{m-1}=x_1+x_0$, hence $x_1=1$. For $i+2\le m$ apply the equations twice to obtain

$$x_{i+1}=x_{m-i-1}+x_{m-i-2}=(x_{i+1}+x_i)+(x_{i+2}+x_{i+1})=x_i+x_{i+2}.$$

Consequently the bits from the right repeat $(a,1,1+a)$ for $a=x_0$. The pair $(x_m,x_{m-1})=(1,1+a)$ forces $m\equiv0\pmod 3$ when $a=1$ and $m\equiv2\pmod 3$ when $a=0$.

Conversely, in the first case the reflected sums $x_{m-i}+x_{m-i-1}$ at residues $i=0,1,2$ give $1,1,0$, and in the second they give $0,1,1$. These are precisely the digits at those residues. The words therefore work in both directions. Their lengths $3k+1,3k+3$ interleave strictly. Appending the corresponding three-bit block proves the recurrences.

## Reproduction

```sh
lake exe cache get
sh reproduce.sh
python3 check_runs.py
```

[Lean](A341943.lean) defines the actual sum over run ends. `RunEnds.fixed_iff_mirrors` proves the bit equations, `classification` proves both directions, `enumerates` identifies the listing with `Nat.nth` of the fixed point predicate and `laws` checks both recurrences. Kernel replay uses only standard Lean axioms. The finite-set bit recovery argument also appears in [PR #228](https://github.com/sarveshkapre/discoveries/pull/228). No other package from the archive is needed.

The Python check groups equal letters directly, matches the digest of the comma-joined second column of [Sigrist’s 8192-entry table](https://oeis.org/A341915/b341915.txt), exhausts inputs below $2^{18}$ and tests the first 1001 predicted entries including zero.

The [permutation entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A341/A341915.seq) also relates this operation to reflected Gray code. [Georg Fischer’s jOEIS implementation](https://github.com/archmageirvine/joeis/blob/063b80999f1625ee30ba3e14c64d322bd8c4c951/src/irvine/oeis/a341/A341943.java) filters fixed points directly. Searches by both identifiers, initial terms, Sigrist, Gray code and reversal found no earlier proof of this classification. Historical priority and independent review remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
