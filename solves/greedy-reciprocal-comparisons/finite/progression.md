# A complete arithmetic progression of reciprocal-sum counterexamples

**Result.** For every integer $n\ge0$, put $h=30n+28$. There is a $B_h$ sequence starting at zero which has greater $\sum_a(a+1)^{-s}$ than the greedy sequence, simultaneously for every real $1\le s\le2$. The same competing prefix of length eight including zero works throughout that interval. In fact it beats every continuation of the first seven positive greedy terms. This removes the starting threshold in the earlier progression argument for [O'Bryant's question](https://arxiv.org/pdf/2312.10910#page=12).

**Scope.** Local computer-assisted proof by Sarvesh Kapre with AI assistance from OpenAI Codex. The greedy identities used for $n\ge3$ are inputs from the previous all-index proof. The new comparison uses exact integers and rational polynomial coefficients. There is no Lean verification of the comparison or independent peer review.

## The two prefixes

For $n=0,1,2$ use the records for $h=28,58,88$ in the finite data. Their validity, greedy exclusions and tail estimates have the separate checks in [the finite proof](README.md).

Suppose $n\ge3$. Use $w$ for greedy, $v$ for the competitor, starting with 0 and 1. Each row below expresses a positive term in its own preceding positive weights, from smallest to largest. Both prefixes share the first three displayed rows.

| Term | Digits |
|---|---|
| $w_2=v_2$ | $30n+29$ |
| $w_3=v_3$ | $1,\ 30n+28$ |
| $w_4=v_4$ | $15n+15,\ 15n+14,\ 15n+14$ |
| $w_5$ | $5n+6,\ 5n+5,\ 5n+4,\ 20n+19$ |
| $w_6$ | $n+4,\ 23n+23,\ 7n+6,\ 6n+4,\ 16n+15$ |
| $v_5$ | $25n+24,\ 5n+5,\ 5n+4,\ 20n+19$ |
| $v_6$ | $24n+24,\ 18n+17,\ 6n+6,\ 8n+8,\ 16n+14$ |
| $v_7$ | $0,\ n+2,\ 10n+12,\ 17n+18,\ 8n+6,\ 12n+12$ |

The [sixth-term table](predicted_digits.tsv) gives the row for $w_6$ in reverse order. For $w_7$ we use only $w_7\ge(11n+11)w_6$. Indeed, writing $n=10m+j$ with $0\le j<10$, the leading digit in the [seventh-term table](fitted_digits.tsv) is $112m+b_j$ with

$$b=(10,22,33,44,55,66,78,89,100,111).$$

All remaining digits are nonnegative. Since $n\ge3$, $112m+b_j\ge11n+11$, even at $j=0$ where $m\ge1$. All these orders exceed the [proved cutoff of 92](../../greedy-bh-sequences/README.md).

## Why the competing prefix is admissible

The top digit in each row exceeds $h/3$. Thus a collision with a newly introduced weight has one or two net copies of that weight. For a fixed number $s_0$ of copies multiply the digit row by $s_0$. We seek a representation on the older positive weights with positive mass at most $h$ and negative mass at most $h-s_0$.

At any step the current vector $u_1,\dots,u_i$ consists of affine integer functions of $n$ on weights $v_1,\dots,v_i$. The desired coefficient at $v_i$ has form $u_i+k$ for an integer $k$. Put $B=\sum_{j<i}u_j v_j$. Its necessary residual condition is

$$B-hv_{i-1}\le k v_i\le B+(h-s_0)v_{i-1}.$$

Expand in $X=n-3$. Every coefficient of $v_i$ is positive. For either bounding polynomial divided by $v_i$, its value at $X\ge0$ is a weighted average of the corresponding ratios of coefficients. The smallest lower ratio and largest upper ratio therefore bound $k$ for the entire half-line. For each such integer subtract $k$ times the row for $v_i$ from the remaining coordinates. Keep the exact integer interval of possible $n$ by imposing on every subset sum of all decided coordinates the lower bound $-(h-s_0)$ and upper bound $h$. Subset sums being bounded is equivalent to the two mass inequalities. At weight 1 the sole remaining coordinate is fixed.

The recursive search leaves no feasible integer interval for any row. For the seventh row it visits 2, 7, 15, 29, 28 and 12 states at dimensions 6 down to 1, including both choices of $s_0$. Appending $h$ times the current largest term plus one always extends a valid prefix, so an infinite competitor exists.

## A short tail estimate

For $p=h/2$ let

$$L(i,r,t)=\sum_{j+k\le i}\binom{i}{j}\binom{i-j}{k}\binom rj\binom tk.$$

This counts signed vectors on $i$ labels with positive mass at most $r$ and negative mass at most $t$. At budgets $(p,p)$ they have distinct values, by moving negative parts to the other side and padding with zeros. Their range has length $h w_i$, hence $1/(w_i+1)\le h/L(i,p,p)$.

At $i\ge9$ it suffices to choose a vector on the first nine coordinates with budgets $(p-4,p)$ and an arbitrary nonnegative vector on the other $i-9$ coordinates of total mass at most four. These give at least $L(9,p-4,p)\binom{i-5}{4}$ different values. Since $\sum_{k\ge0}\binom{k+4}{4}^{-1}=4/3$ by telescoping, the entire order-one tail from index eight is bounded by

$$T=\frac{h}{L(8,p,p)}+\frac{4h}{3L(9,p-4,p)}.$$

For the three smaller orders use their certified finite tail bounds in place of this formula.

## One comparison for all exponents

Write $a=w_5+1$, $b=w_6+1$, and $c=(11n+11)w_6+1$ for $n\ge3$, using $c=w_7+1$ in the three earlier cases. Write $A,B,C$ for one plus the corresponding rival terms. We have $A>a,\ B<b<c<C$. Relative to keeping the greedy prefix, the normalized gain at the sixth term after multiplying by $b^{s+1}/s$ is at least $b-B$ by the mean value theorem. The total possible losses, including discarding the competitor's entire positive tail, are at most

$$
 (A-a)(b/a)^{s+1}+(C-c)(b/c)^{s+1}+b^2T(b/c)^{s-1}.
$$

Indeed, the greedy seventh contribution is at most $c^{-s}$, and the unnormalized tail is at most $c^{1-s}T$. We used $1/s\le1$ on the tail. The displayed expression is convex in $s$, so it suffices to bound it at $1$ and $2$.

At both endpoints the loss is strictly below $b-B$. For $n\ge3$ the verifier subtracts the loss from $b-B$, clears positive denominators and checks every coefficient of the result in $X=n-3$ is nonnegative, with a positive constant term. The two polynomials have degrees 43 and 66. For the three smaller orders it compares the rational endpoint expressions directly.

## Replay

    python3 -I -B check.py 28 58 88
    python3 -I -B progression.py

These commands run the new finite and polynomial arguments. The earlier greedy formulas are documented in [the all-index proof](../../greedy-bh-sequences/README.md). The all-index replay is separate.
