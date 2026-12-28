# A matching transform for the sums in MathOverflow 486535

[Question 486535](https://mathoverflow.net/questions/486535), posted by
user231922 on 24 January 2025, asks whether the first $2^n$ rows of
Mikhail Kurkov’s [A358612](https://oeis.org/A358612) have total

$$
\sum_{i=0}^{2^n-1}\sum_{k=1}^{\mathrm{wt}(i)+2}T(i,k)
=\sum_{k=1}^{n+1}{n+1\brace k}a(k+1).
$$

**Yes, for every $n\ge0$.** Here $\mathrm{wt}$ counts binary ones, the
braces are Stirling numbers of the second kind and $a$ is
[A001475](https://oeis.org/A001475), with $a(1)=1$, $a(2)=2$ and
$a(m)=a(m-1)+m a(m-2)$ for $m\ge3$. The first totals are
$2,7,30,153,898$. We prove a stronger identity for arbitrary column weights.

## Remove the division

Start with row zero supported only at $C(0,1)=1$ and put $C(i,0)=0$. Appending a binary digit gives, for $k\ge1$,

$$
C(2i,k)=k C(i,k),\qquad
C(2i+1,k)=k C(i,k)+C(i,k-1).
$$

Leading zeros preserve the initial row. Hence $C(i,k)=0$ for
$k>\mathrm{wt}(i)+1$. Take one more unrestricted step,

$$
T(i,k)=k C(i,k)+C(i,k-1)=C(2i+1,k).
$$

This gives the initial row $(1,1)$, first column one, the specified
support and the odd branch of the question. For the even branch use

$$
T(2i,k)+T(i,k)=k\big(T(i,k)+C(i,k)\big),\qquad
T(2i,k+1)=(k+1)T(i,k+1)-C(i,k).
$$

Eliminating $C(i,k)$ gives precisely the proposed rule with divisor $k$
at column $k+1$. In particular that division is exact. The
[original row convention](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A358/A358612.seq)
sets missing entries to zero. These equations determine each row from
earlier rows, reading from left to right.

## Turn a binary step into a matching

For any weight $f$ on the nonnegative integers define

$$
U f(k)=k f(k)+f(k+1),\qquad V f(k)=2k f(k)+f(k+1).
$$

Let $B_n(f)=\sum_{i<2^n}\sum_k C(i,k)f(k)$ and
$H_m(f)=\sum_k {m\brace k} f(k)$. The binary branches and the usual
Stirling recursion give

$$
B_0(f)=f(1),\quad B_{n+1}(f)=B_n(Vf),\qquad H_{m+1}(f)=H_m(Uf).
$$

Write $P f(k)$ for the sum of $f(b)$ over partitions of $k$ labelled
points into $b$ singletons and pairs combined. Each pair is one block.
Then $U(Pf)=P(Vf)$. Indeed a partition with $b$ blocks has $2b-k$
singletons. The extra point can join any of those or form a new block.
Together with the $k$ copies in $U$, this gives $2b f(b)+f(b+1)$.

Since $H_1(Pf)=f(1)$, induction yields the weighted identity
$B_n(f)=H_{n+1}(Pf)$. In Lean the matching transform is defined by the
equivalent recurrence that isolates the largest point.

## Identify the shift

The sum over the $T$ columns is $B_n(f)$ for $f(b)=b+1$.
Put $I_k=P1(k)$, the number of involutions. Using the preceding identity
of operators on the constant function one gives

$$
2Pf(k)=k I_k+I_{k+1}+I_k=I_{k+2}.
$$

The last equality follows by deciding whether the largest point is fixed.
The same recurrence and the initial values $I_2=2$, $I_3=4$ give
$I_{k+2}=2a(k+1)$, also recorded in [A001475](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A001/A001475.seq).
Substitution proves the stated sum.

## Sources and scope

Kurkov introduced A358612 on 23 November 2022. Haobo Ma and Wenlin Zhang’s
[November 2026 paper](https://doi.org/10.5281/zenodo.24446051) proves
the binary block identity and related row results. The two-branch
factorization above is consistent with their block formula. Their
[coverage table](https://github.com/mathesis-papers/10.5281-zenodo.24446051-kurkov-s-binary-stirling-row-edge-and-extensions-of-ehrenborg-steingrimsson/blob/064eb155948f044468f4ead75748219164018160/manuscript/note.tex) explicitly leaves MO 486535 outside
its scope. The [Left to Solve submission for A358612](https://github.com/lefttosolve2/open-math-agents/pull/92926)
concerns the row edge, signed transform and block identity. This submission
addresses the dyadic aggregate, with no separate claim for those results
or the involution interpretation. On 28 December 2026 the question had
no posted answer. Searches by question number, both sequences, title and
related results found no prior resolution. Independent review pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
proof, formalization and checks.

## Reproduction

From this directory with Elan and Python 3.10 or later, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_blocks.py
```

[Lean](MO486535.lean) proves the source equations, exact division and
uniqueness in positive columns. `DyadicStirling.dyadic` is the weighted
identity, `conjecture` applies to every table satisfying the source rules,
and `solution` uses the constructed table. The runner checks axioms and
replays the module on Lean 4.33.1.

[Python](check_blocks.py) follows the original quotient rule for 65,536
rows and compares the published prefixes. At each dyadic cutoff through
$n=16$ it recovers every $C$ column by exact division and checks it
against explicit matching counts $k!/(2^j j!(k-2j)!)$ for $j$ pairs.
It separately compares the total with the shifted Stirling transform.
