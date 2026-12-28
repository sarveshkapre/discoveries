# A uniform estimate for Paul Tek’s greedy triangle

[Tek’s A185290](https://oeis.org/A185290) (23 April 2013,
[pinned entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A185/A185290.seq)) predicts
$T(n,k)\sim n2^k$ as $n$ grows. With the entry’s **one-based** indices,
the prediction holds for every fixed column. More precisely, throughout
$1\le k\le n$,

$$
\left|\frac{T(n,k)}{2^k}-\left(n-\frac{k+1}{2}\right)\right|
\le \lfloor\log_2 n\rfloor+8.
$$

Thus if $k/n\to\alpha$ the ratio $T(n,k)/(n2^k)$ tends to
$1-\alpha/2$. In particular the diagonal limit is **one half**.

## The construction

Read rows from left to right. Start each row with the least unused
positive integer. Elsewhere take the least unused integer at least the
sum of the entry on the left and the one above that entry. The first
rows are

```text
1
2  3
4  6   9
5 10  16  25
7 12  22  38  63
```

At every step only finitely many values are forbidden. The first column
is strictly increasing, so every positive integer is eventually used.
At the first disagreement with any other eligible permutation, that
permutation cannot have taken a smaller legal value. This proves the
required lexicographic property.

For the proof set $A(r,j)=T(r+j+1,j+1)$ and $F(r)=A(r,0)$, starting
$r,j$ at zero. The threshold for $A(r,j+1)$ is

$$
s=A(r,j)+A(r+1,j).
$$

All columns increase strictly. Indeed, if column $j$ increases, so do
the thresholds for column $j+1$. A later smaller choice would have been
available at the earlier step. This proves the induction and implies
$A(r,j+1)>2A(r,j)$ and $A(0,j)\ge2^j$.

**First-column bound on a choice.** If $s\le F(m)$ then $A(r,j+1)<F(m)$.
The threshold strictly exceeds the first entry of its own row. Thus
$F(m)$ belongs to a later row and was still free at this step. Equality
is excluded by distinctness.

## Count the two parents

Fix $y=F(q)$. Among the $y-1$ positive integers below $y$, exactly
$q$ lie in the first column. Let $H=y-1-q$ count the rest.

- Map each of the $H$ entries to its smaller parent $A(r,j)$. This is
  injective, and that parent is below half the child. Hence
  $H\le\lfloor(y-1)/2\rfloor$.
- Conversely take any entry $A(r+1,j)\le\lfloor y/2\rfloor$.
  It is the larger parent of a unique child whose threshold is at most
  $y$. The first-column bound puts this child below $y$. The only
  entries without this role are $A(0,j)$, and at most
  $1+\lfloor\log_2 y\rfloor$ of those are below $y$.

Combining the two injections gives

$$
F(q)\le2q+1,\qquad
2q\le F(q)+2\lfloor\log_2 F(q)\rfloor+1.
$$

For any threshold $s$ take the first $F(m)\ge s$. Apply the second
inequality at $m-1$ and the first at $m$. The case $m=0$ is immediate.
By the first-column bound,

$$
s\le A(r,j+1)\le s+2\lfloor\log_2 s\rfloor+3.
$$

## Keeping the error uniform

Fix a row bound $n$ and put $L=\lfloor\log_2 n\rfloor$. For $r+j<n$
a crude induction gives $A(r,j)\le 2^{4j+1}n$. The first column satisfies
this, and the jump estimate is at most $6s$ for $s\ge1$, so a factor of
16 per column more than suffices. It follows that the excess above the
sum of the two parents is at most $8j+2L+7$ at the step from $j$ to $j+1$.

Write $B(r,j)=2^j(2r+j)$. This satisfies the parent-sum recurrence
exactly. With $f(j)=8j+2L+15$, we claim

$$
-2^j(2L+3)\le A(r,j)-B(r,j)
\le 2^j(2L+16)-f(j).
$$

The first-column inequalities give the base case since $F(r)\le2n$.
The lower bounds add. The upper bounds add with enough to spare because
$2f(j)-f(j+1)=8j+2L+7$, precisely the allowed excess.
Taking $r=n-k$ and $j=k-1$ proves the stated estimate.

## Reproduction

Run from this directory with Lean 4.33.1 and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_triangle.py
```

- In `GreedyTriangle`, `greedy` verifies the well-founded construction,
  `lexicographic` excludes a smaller first disagreement, and
  `Greedy.covers` proves coverage. `Greedy.leading` and `Greedy.overshoot`
  prove the two counting bounds. `estimate` verifies the uniform
  inequality. `moving` gives the normalized limit with the column
  correction, and `fixed_column` and `diagonal_limit` give both limits
  discussed above. The script prints axiom sets and runs `leanchecker`.
- Python fills 700 rows (245,350 entries) with a set of used integers,
  checks both error bounds with integer arithmetic, and reproduces
  the SHA-256 of [Tek’s 10,000-term table](https://oeis.org/A185290/b185290.txt),
  `62567f5d0acaca92417ab7293f02545c04f636bfff1bfc5afaffd47cf914b4ce`.

## Comparison and attribution

[Zorach’s A035312](https://oeis.org/A035312) uses equality at every
interior step and varies the first entry until a full row works.
Its [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/pull/40889)
asks about coverage under that rule. Tek chooses the first entry
unconditionally and may skip used sums inside each row. The argument
here depends on that distinction.

Searches on 28 December 2026 by identifier, author, additive triangles
and first-column asymptotics located no earlier resolution of Tek’s
question. Independent review remains open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
proof, formalization and independent check.
