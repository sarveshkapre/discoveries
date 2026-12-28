# Nagel's triangle counts primitive Fishburn matrices on its left edge

Nicolas Nagel's [A318301](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A318/A318301.seq)
(August 24, 2018) starts at $T(0,0)=1$. For $0\le k\le n$ and $n>0$,

$$T(n,k)=\sum_{i<k}T(n,i)+\sum_{k\le i<n}T(n-1,i).$$

**Theorem.** For every $n\ge0$, $T(n,0)$ counts upper triangular binary
$n$ by $n$ matrices with every row and column nonempty, including the
empty matrix for $n=0$. This proves the proposed identification with
N. J. A. Sloane's [A005321](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A005/A005321.seq).

## A signed count of column choices

Give a matrix $m$ extra rows above the triangle. These rows may be empty.
The ordinary $n$ rows must be nonempty. Form a signed sum $P_n(m)$ over
subsets of ordinary rows, allowing ones only in the chosen rows and in
the extra rows. The sign is $(-1)$ to the number of omitted rows.
A column with $a$ available rows has $2^a-1$ choices of nonempty support.
For a fixed matrix each empty ordinary row cancels its two choices in
the subset. Thus $P_n(0)$ counts exactly the required matrices.

Write $P_0=1$ and $P_{n+1}=MP_n$. Considering the first ordinary row
and the first column gives

$$(Mf)(m)=(2^{m+1}-1)f(m+1)-(2^m-1)f(m).$$

Indeed, if we allow that row, it becomes an extra available row in all
later columns. Omitting it changes the sign.

## Recovering the diagonal

Subtract adjacent entries in Nagel's defining sum. We obtain
$T(n,k+1)=2T(n,k)-T(n-1,k)$. Also $T(1,0)=1$ and
$T(n+1,0)=2T(n,n)$ for $n\ge1$, since the last entry equals the sum
of the preceding entries in its row.

Put $Q_k=(2M-I)^k1$. The key identity for $m\ge1$ is

$$P_{k+1}(m)=2^m\big(2Q_k(m)-Q_k(m-1)\big).$$

At $k=0$ both sides are $2^m$. For the induction step, set $x=2^m$
and $q_i=Q_k(i)$. Substituting the induction hypothesis into $MP_{k+1}$
and dividing by $x$ gives

$$2(2x-1)(2q_{m+1}-q_m)-(x-1)(2q_m-q_{m-1}).$$

Expanding $2Q_{k+1}(m)-Q_{k+1}(m-1)$ gives the same expression.
At $m=0$ the transfer simply evaluates its argument at 1. Hence

$$P_{k+2}(0)=P_{k+1}(1)=2(2Q_k(1)-Q_k(0))=2Q_{k+1}(0).$$

Now $(M^{n-k}Q_k)(0)$ obeys the adjacent-entry rule by construction.
The last display gives its row boundary, and $P_0(0)=P_1(0)=1$.
Induction over rows and then columns proves $T(n,k)=(M^{n-k}Q_k)(0)$.
Taking $k=0$ finishes the proof.

## Scope and reproduction

[Vít Jelínek, Lemma 2.8 and Theorem 2.1](https://arxiv.org/abs/1106.2261)
give a multivariate matrix recurrence and generating function.
[Lucas Daniel Flowers](https://github.com/lflowers01/oeis-a289315/tree/6c2d369fc6d0c8bd4124f42305fd12858861b1d3)
treats generalized Fishburn series and continued fractions, including
the binary case. Those results concern the matrix side. The claim here
is the identification with Nagel's particular triangle. Searches for both
identifiers and the recurrence on December 27, 2026 located no prior
proof of that identification. Independent priority review is pending.

The [Lean proof](A318301.lean) uses column supports indexed by `Fin n`.
`FishburnEdge.count_zero` proves inclusion–exclusion, `row_sum` checks
the original two sums and `left_edge` proves the cardinality identity.
From this directory with Lean 4.33.1 and the pinned Mathlib run

```sh
lake exe cache get
sh reproduce.sh
python3 check_edge.py
```

The independent check uses unsigned counts indexed by how many rows
have been hit, and evaluates the original sums directly. With
[Vincenzo Librandi's table](https://oeis.org/A005321/b005321.txt)
as the optional argument `python3 check_edge.py b005321.txt` it matched
all 81 values from 0 to 80. The file's SHA-256 was
`98acbd597fd786a9a2d25bfe992152138b64c5bdbe7fcf11901f6b5d10cef492`.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof,
formalized it, wrote the exposition and ran the checks.

The original [pull request #168](https://github.com/sarveshkapre/discoveries/pull/168) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
