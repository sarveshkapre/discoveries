# Three fractional-part sums for a quadratic irrational

Paul D. Hanna’s December 6, 2026 [conjectures C.1–C.3](https://oeis.org/A152422)
concern $z=(\sqrt3-1)/2$, the number tabulated by Geoffrey Caveney in
A152422. Write $u=1/z=1+\sqrt3$ and $\{y\}=y-\lfloor y\rfloor$.
All three series converge and have the proposed values.

$$\begin{aligned}
\mathrm{C.1}\qquad \sum_{k\ge1}\{u^k\}z^k&=z,\\
\mathrm{C.2}\qquad \sum_{k\ge1}\{u^{2k-1}\}z^{2k-1}&=\frac{z}{2(1-z)}=\frac{\sqrt3}{6},\\
\mathrm{C.3}\qquad \sum_{k\ge1}\{u^{2k-1}\}&=\frac{1}{1-z}=\frac{3+\sqrt3}{3}.
\end{aligned}$$

## One calculation for all three

More generally take $0<r<1$ with $p=u-r$ and $q=ur$ integers. Then $u$
and $-r$ are the roots of $t^2-pt-q$. The traces $s_k=u^k+(-r)^k$
are integers, since $s_0=2$, $s_1=p$ and $s_{k+2}=p s_{k+1}+q s_k$.

Thus for $k\ge1$, the fractional part of $u^k$ is $r^k$ at odd indices
and $1-r^k$ at even indices. In particular the odd subseries converges
even without weights. For $0\le x\le1$,

$$\sum_{j\ge0}\{u^{2j+1}\}x^{2j+1}=\frac{rx}{1-(rx)^2}.$$

For $0\le x<1$, adding the even terms gives

$$\sum_{k\ge1}\{u^k\}x^k=
\frac{rx}{1-(rx)^2}+\frac{x^2}{1-x^2}-\frac{(rx)^2}{1-(rx)^2}.$$

In Hanna’s case $r=\sqrt3-1$ and $p=q=2$. In the odd formula $x=z$
gives C.2 and $x=1$ gives C.3. For C.1, use $x=z$ in the full formula.
The even contribution simplifies to $z-\sqrt3/6$, leaving $z$.

## Earlier work and scope

The conjugate trick is classical. In [two 2020 answers](https://math.stackexchange.com/questions/3879303/sum-of-fractional-parts),
Sangchul Lee and PM 2Ring evaluate the unweighted odd sum for $1+\sqrt2$.
That pair has $q=1$. Here the two generating functions work with arbitrary
integral $p,q$ under the stated hypotheses and yield the three values for
$q=2$ in the [OEIS snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A152/A152422.seq).

Searches on December 28, 2026 for A152422, Hanna, odd powers of
$1+\sqrt3$ and generating functions of fractional parts of quadratic
Pisot powers covered OEIS, GitHub, web results, Crossref and DataCite.
No earlier proof of this set of sums was found. Independent review and
historical priority remain open. This is one problem with three evaluations.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the argument,
formalized the proof and prepared the checks and exposition.

## Replay

From this directory with elan and Python 3, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_sums.py
```

Lean 4.33.1 proves convergence with `HasSum`. In `FractionalPowers`,
`odd_part`, `even_part`, `odd_series` and `series` cover the general pair.
`all_powers`, `odd_weighted` and `odd_unweighted` check Hanna’s exact
expressions. The script prints the axioms (only `propext`, `Classical.choice`,
`Quot.sound`) and replays the module with `leanchecker`.

For the independent numerical check, write $u^k=a+b\sqrt3$ with integer
coefficients and compute its floor as $a+\lfloor\sqrt{3b^2}\rfloor$
by integer square root. With 550 decimal digits of working precision
and exponents through 600, all three partial sums differed from the
claimed values by less than $10^{-80}$. This checks indexing and scale.

The original [pull request #195](https://github.com/sarveshkapre/discoveries/pull/195) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
