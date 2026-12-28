# Which weights occur in a circulant triangle?

[R. J. Mathar’s A283797](https://oeis.org/A283797) (16 March 2017)
counts distinct binary matrices with common row sum, column sum and
trace $k$. Each successive row is a fixed circular shift of its predecessor.
Mathar observed a zero at every odd weight in even dimensions.

For $n>0$ take left shift $q$, so $M_{ij}=f(j+qi)$ with indices modulo $n$.
For right shift $q$, replace $q$ below by $-q$ modulo $n$.

**Fixed shift.** A matrix exists exactly when
$0\le k\le n$, $\gcd(n,q)\mid k$ and $\gcd(n,q+1)\mid k$.

**All shifts.** In the triangle, $T(n,k)>0$ exactly when
$0\le k\le n$ and $\gcd(n,2)\mid k$. Thus the proposed zeros are
precisely the missing weights. The initial empty matrix gives $T(0,0)=1$.

## One argument for columns and the diagonal

A line of stride $r$ reads $f(a+ri)$ as $i$ runs through all residues.
If $d=\gcd(n,r)$, translating $i$ by $n/d$ preserves every entry. Its
weight must therefore be divisible by $d$. In Lean, summing the indices
of the ones before and after translation gives $k(n/d)=0$ modulo $n$.
Use stride $q$ for any column and $q+1$ for the diagonal.

For sufficiency take $f$ equal to one exactly at residues $0,\ldots,k-1$.
Each line of stride $r$ traverses one class modulo $d$, repeating each
member $d$ times. If $d\mid k$, the initial interval has $k/d$ ones in
each class, giving line sum $k$ for every offset. Rows have stride one.

The formal proof captures this uniformity without counting classes. If
$[x]$ is the representative in $[0,n)$, then
$[x]+nf(x)=[x-k]+k$. Since $ru=k$ modulo $n$ has a solution, subtracting
$k$ just permutes the summands on this line by $i\mapsto i-u$.

For even $n$ one of $q,q+1$ is even, forcing $k$ even. Conversely,
shift one realizes every allowed $k$, including in odd dimensions.
Reduce the shift modulo $n$ for the one-cell board.

## Counting distinct matrices

Here is a further calculation, in writing and Python. Let $F(n,q,k)$ count
first rows for a fixed shift. If the divisibility tests fail it is zero.
Otherwise put $d=\gcd(n,q)$, $e=\gcd(n,q+1)$ and $h=n/(de)$. Then

$$
F(n,q,k)=[z^{k/e}]\left(\sum_{j=0}^{\min(h,k/d)}
 \binom h j\binom{n/d-h}{k/d-j} z^j\right)^d .
$$

Columns impose exactly $k/d$ ones in each residue class modulo $d$.
The trace imposes $k/e$ ones at multiples of $e$. As $d$ and $e$ are
coprime, each class has $h$ such marked positions. Choosing $j$ marked
ones in each class gives the coefficient above.

Let $P(n,q,k)$ be the same count restricted to first rows of least period
$n$. A row that repeats $r$ identical blocks has $r\mid\gcd(n,k)$.
Its matrix repeats a smaller square in both directions, so each row sum,
column sum and trace is multiplied by $r$. Partitioning by **least** period,

$$
 F(n,q,k)=\sum_{r\mid\gcd(n,k)}
 P(n/r,q\bmod(n/r),k/r).
$$

This determines $P$ recursively. For a first row of least period $p$,
two shifts give the same matrix precisely when they agree modulo $p$,
as the second row determines the shift modulo $p$. This is immediate
when $n=1$. Consequently, for $n>0$,

$$
 T(n,k)=\sum_{r\mid\gcd(n,k)}\sum_{q=0}^{n/r-1}P(n/r,q,k/r).
$$

## Verification and sources

In [A283797.lean](A283797.lean), `CyclicLines.fixed_shift` proves both
directions, `CyclicLines.support` handles distinct matrices and
`CyclicLines.parity` proves the original statement. The fixed-shift
counting formula and period calculation above are separate from Lean.

```sh
lake exe cache get
sh reproduce.sh
python3 check_shifts.py
```

The five checked declarations replay with only `propext`, `Classical.choice`
and `Quot.sound`. The script compares the formulas with literal rotations
of all binary first rows for every shift through size 13, deduplicates
matrices and matches a digest of all 105 entries in the
[example rows](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A283/A283797.seq).

[A283795](https://oeis.org/A283795) specifies the shift convention.
[A283798](https://oeis.org/A283798) additionally imposes symmetry and
has a separate [known counterexample](https://github.com/lefttosolve2/open-math-agents/blob/60493292fd9927dda5caa1c14ef3c2eeb212e025/proofs/oeis-a283798.lean)
at $(15,3)$, which is outside this claim. Searches on 28 December 2026
by all three identifiers, circulant shifts, trace, marginal weights and
parity found no earlier resolution of Mathar’s observation for A283797.
The elementary periodicity argument uses standard facts on cyclic groups.
Historical priority is unconfirmed.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof,
formalization and checks. Independent review pending.
