# A recurrence for the unsigned staircase sums

Peter Bala conjectured the following identity on March 25, 2020 for Wolfdieter Lang’s [A062747](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A062/A062747.seq). With $a_0=1$ and $a_1=7$, for every $n\ge 2$,

$$
n(2n+1)a_n=(4n-3)(13n-4)a_{n-1}+6(3n-1)(3n-2)a_{n-2}.
$$

The entry uses the sum of **absolute values** in row $n$ of [A062746](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A062/A062746.seq). The signed sum would instead be 1.

## Proof

Put $C_n=\binom{3n}{n}/(2n+1)$. In the [corrected formula](https://oeis.org/A062747) of March 26, 2020, reverse the summation index to get

$$
a_n=2\sum_{k=0}^n (-1)^{n-k}4^k C_k-(-1)^n.
$$

Every term but the last cancels when we add successive rows. Thus $b_n=a_n+a_{n-1}=2\cdot 4^n C_n$ for $n\ge 1$. The factorial expression $C_n=(3n)!/(n!(2n+1)!)$ gives

$$
n(2n+1)b_n=6(3n-1)(3n-2)b_{n-1}\qquad(n\ge 2).
$$

Substitute the two adjacent sums. The middle coefficient is
$6(3n-1)(3n-2)-n(2n+1)=(4n-3)(13n-4)$, as required. The first two values follow directly from the sum.

## Why the absolute values agree

Here is an independent justification of the entry’s formula from the array definition. Write $N_n(x)$ for the signed row polynomial. Lang’s recursion starts with $N_0=1$ and gives

$$
xN_n(x)=N_{n-1}(x)-C_n(1-x)^{2n+1}\qquad(n\ge1).
$$

Set $C(t)=\sum C_n t^n$. Then $C=1+tC^3$, since Lagrange inversion for $U=t(1+U)^3$ gives $[t^n]U=\binom{3n}{n-1}/n=C_n$ for $n>0$. Put $F=zC(tz^2)$, so $F=z+tF^3$. In the ring of formal series in $t$ with polynomial coefficients, define

$$
S=\frac{1}{1-t(1+F+F^2)}.
$$

All its coefficients in $t,z$ are nonnegative. The cubic gives $(z-1+t)S=F-1$. Taking coefficients of $t^n$ and setting $z=1-x$ recovers exactly Lang’s recursion, including the constant row. Hence $[t^n]S=N_n(1-z)$. At $z=1+y$ this shows $N_n(-y)$ has nonnegative coefficients, so $N_n(-1)$ is the unsigned sum. Setting $x=-1$ in the recursion gives the same adjacent sums and the same initial value as above.

## Reproduce

Run in this directory with Lean managed by elan and Python 3 available.

```sh
lake exe cache get
sh reproduce.sh
python3 check_rows.py
```

[The Lean file](A062747.lean) uses the explicit finite sum over the rationals. `Staircase.initial` and `Staircase.recurrence` are unconditional. The latter uses $n+2$ for the source index to avoid truncated subtraction. `Staircase.adjacent` proves the cancellation. `Staircase.at_neg_one` connects the sum to every row family satisfying Lang’s polynomial recursion. The generating-series proof of the sign convention above is on paper. [The independent check](check_rows.py) reconstructs the signed rows through 100 with integer arithmetic, then takes absolute values.

The script compiles with Lean 4.33.1 and the [pinned Mathlib](lakefile.toml), checks the axiom reports and runs `leanchecker`. All four reports list only `propext`, `Classical.choice` and `Quot.sound`.

## Attribution and scope

Lang defined the two arrays in 2001. Bala stated the recurrence and corrected the finite sum. Václav Kotešovec supplied related higher-arity recurrences in [A062752](https://oeis.org/A062752) and [A062987](https://oeis.org/A062987). The contribution here is the proof of Bala’s ternary case, including the sign argument and a formal verification of the recurrence. A later comparison on December 28, 2026 supersedes the original search conclusion. The Prizmic collection already proves Bala’s recurrence from the explicit finite sum.

[Earlier finite-sum proof](https://github.com/markprizmic1-source/oeis-conjecture-proofs/commit/f94ee99a44561beacd762e6470401d49fc02e975)

Priority and statement alignment remain subject to independent review.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex selected the question, developed the proof, wrote the Lean and Python files and ran the checks. The package contains original code. OEIS records and Mathlib are linked dependencies with their respective licenses retained upstream.

The original [pull request #154](https://github.com/sarveshkapre/discoveries/pull/154) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
