# Minimum permanent of a Hessenberg–Toeplitz matrix

For every $n\ge2$, put 1 on the subdiagonal, 2 on the main diagonal and $3,\ldots,n+1$ on the successive superdiagonals. **This arrangement minimizes the permanent.** Consequently the minima in [OEIS A403329](https://oeis.org/A403329) start with $a(2)=7$, $a(3)=24$ and satisfy Fatih Sik’s conjecture

$$a(n)=4a(n-1)-2a(n-2)\qquad(n\ge4).$$

The first two orders explain the cutoff. The empty permanent is 1. At order one, the parameter on the subdiagonal is unused, so the minimum is 1 while the displayed assignment gives 2. The proof makes no uniqueness assertion.

## The comparison

Write $b$ for the subdiagonal and $d_1,\ldots,d_n$ for the first row. These $n+1$ parameters permute $1,\ldots,n+1$. Let $P_m$ be the permanent of the leading square of order $m$ for a fixed assignment, with $P_0=1$. Choosing column $j$ in the first row forces the next $j-1$ rows to use their subdiagonal entries, in order. This gives the classical expansion

$$P_m=\sum_{j=1}^m d_j b^{j-1}P_{m-j}.$$

The Lean proof starts with `Matrix.permanent`, the sum over permutations. The auxiliary permanent `H` shifts the first row to the left by a specified number of places. Expanding in the first column gives `step` and recovers the terms of this sum one at a time.

For the proposed arrangement let $Q_m$ denote the corresponding permanent. Then $Q_0=1$, $Q_1=2$ and the weights are $2,3,4,\ldots$. Taking two successive differences in the expansion gives $Q_m+2Q_{m-2}=4Q_{m-1}$ for $m\ge3$. In Lean the same cancellation follows from the affine dependence of the first row on its shift.

### When the main diagonal is at least two

For each $k\le n$ we have

$$\sum_{j=1}^k d_j b^{j-1}\ \ge\ \sum_{j=1}^k (j+1).$$

The case $k=1$ uses $d_1\ge2$. For $k\ge2$, the $k+1$ distinct positive numbers $b,d_1,\ldots,d_k$ have sum at least $1+\cdots+(k+1)$. Removing $b$ instead of 1 costs $b-1$. Weighting $d_2$ by $b$ gains $(b-1)d_2$, which covers this cost.

Inductively substitute $Q_{m-j}$ as lower bounds for $P_{m-j}$. These multipliers decrease with $j$, so the prefix inequalities suffice. In detail, put $E_k=\sum_{j=1}^k(d_j b^{j-1}-(j+1))$. The difference after substitution is

$$E_m Q_0+\sum_{k=1}^{m-1} E_k(Q_{m-k}-Q_{m-k-1})\ge0.$$

### When the main diagonal is one

Here the first prefix inequality fails. But $b,d_2,d_3$ are distinct integers at least two whenever the three exist. Hence $bd_2\ge6$ and $b^2d_3\ge12$. In particular $P_2\ge7$. Also

$$P_3=1+2bd_2+b^2d_3\ge29.$$

Indeed, for $b=2$ the sum $d_2+d_3$ is at least 7. For $b\ge3$ the two nonconstant terms contribute at least 12 and 18. Keeping only the first three terms of the expansion gives

$$P_m\ge P_{m-1}+6P_{m-2}+12P_{m-3}.$$

At order four this gives at least $29+42+12=83>82=Q_4$. For $m\ge5$ the same expression in $Q$ dominates $Q_m$. Subtracting $Q_m$ and using its recurrence gives $18Q_{m-3}-4Q_{m-2}\ge0$, since $Q_{m-2}\le4Q_{m-3}$. Induction starting at orders two, three and four completes the comparison.

## Verification

From this directory with Elan installed, run

```sh
lake exe cache get
sh reproduce.sh
python3 small_orders.py
```

[The formal proof](A403329.lean) uses Lean 4.33.1 with the Mathlib revision in [lakefile.toml](lakefile.toml). The script recompiles with implicit variable creation disabled, prints the axiom dependencies and replays the module with `leanchecker`. The three declarations in `HessenbergMinimum` are

- `rising_minimizes` for the exact minimum over all admissible assignments at every order $n+2$,
- `minimum_initial` for the starting values,
- `minimum_recurrence` for the additive form at every order $n+4$, avoiding subtraction on natural numbers.

The recorded dependencies are `propext`, `Classical.choice` and `Quot.sound`. The separate Python check enumerates permutations of both the bands and the columns through order six. It returns `[1, 1, 7, 24, 82, 280, 956]` and is not needed by the formal proof.

## Sources and credit

Stefano Spezia introduced the [minimum problem](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A403/A403329.seq). Fatih Sik conjectured the recurrence on December 10, 2026. His [search notes](https://github.com/FatihSik/oeis/blob/44f33375de33f2bd1beb49803e713a3ee4617f4a/A403325-hessenberg-toeplitz/README.md) give the band convention, expansion, candidate and computations through order 16. The [related maximum problem](https://aixiv.online/problems/siks-conjecture-a403328-a403267) has a different objective.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex selected this question, developed the comparison argument, wrote the Lean and Python files and ran the checks. The contribution is the all-order minimum comparison and its formal consequence. A later comparison on December 28, 2026 supersedes the original search conclusion. Franco Celeste proved the minimum and recurrence before this submission. Shih also determined the equality cases.

[Shih on equality](https://doi.org/10.5281/zenodo.25430374) · [Celeste on the minimum](https://github.com/FrancoCelesteAI/a403329/blob/7e0cb99728bbc74902749f178ed0dacb44a74cd7/written/proof.md)

Independent priority and mathematical review remain open.

The package uses original proof code. OEIS data, Sik’s program and Mathlib are linked or referenced dependencies, with their respective licenses retained upstream.

The original [pull request #153](https://github.com/sarveshkapre/discoveries/pull/153) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
