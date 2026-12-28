# A universal choice of the sum in A248033

Derek Orr asked on 29 September 2014 whether [A248033](https://oeis.org/A248033)
exists for every $n>0$. The [source at revision 8](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A248/A248033.seq)
uses the usual $F_0=0$, $F_1=1$. Its programs start the search at $k=1$.

**Theorem.** For every positive $n$ there are arbitrarily large positive
$k$ such that $k+n\mid F_n^2+F_k^2$. The least such $k$ satisfies

$$a(n)\le 5^{1+\lfloor\log_5 n\rfloor}-n\le 4n.$$

For instance $n=6$ gives $k=19$. The construction need not minimize $k$.
At $n=5$ it gives 20 while $k=5$ already works.

## Which odd totals work for every split?

Fix an odd $m$. The following are equivalent.

1. For every $k>0$, $n\ge 0$ with $k+n=m$, we have $m\mid F_n^2+F_k^2$.
2. $m\mid F_m$.

For sufficiency apply Catalan's identity with starting index $m$ and
displacement $-k$. The sign is negative because $m$ is odd. Since
$F_{-k}^2=F_k^2$, the result is

$$F_n^2+F_k^2=F_m F_{n-k}.$$

Conversely, write $m=2t+1$ and take $n=t$, $k=t+1$. The sum of squares
then equals $F_m$. Allowing $n=0$ in this characterization covers $m=1$.

## Finding a total

All powers of five belong to [A023172](https://oeis.org/A023172).
In particular, Max Alekseyev noted in 2009 that $5F_j\mid F_{5j}$.
For completeness the formalization expands the Fibonacci addition rule.
With $x=F_j$ and $y=F_{j-1}$ this gives

$$F_{5j}=5x(x^4+3x^3y+4x^2y^2+2xy^3+y^4).$$

Starting at 1 gives $5^e\mid F_{5^e}$ by induction. Thus any power
$m=5^e>n$ yields the positive witness $k=m-n$. Such witnesses are
unbounded. Taking the first power strictly above $n$ gives $m\le5n$,
proving the claimed bound on the minimum.

## Verification

With elan and Python 3 in this directory, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_fibonacci.py
```

[The Lean file](A248033.lean) proves `SquaredFibonacci.all_splits`,
`at_power`, `unbounded` and `least`. These include exact divisibility,
arbitrarily large witnesses, existence of the least **positive** witness
and its $4n$ bound. The independent Python check computes the first 77
minima directly, compares their digest with Orr's table, then uses modular
doubling to check 30,000 witnesses without Catalan's identity.

## Scope and credit

Orr's entry gives a search and data. The 2025 Mathematica program
is by Stefano Spezia. The divisibility of powers of five and Catalan's
identity are prior results. We use Monica Omar's
[Mathlib formalization of Catalan's identity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Int/Fib/Lemmas.lean).
The contribution here is the criterion for a universal odd total and
its application to Orr's squared sum.
[A248032](https://oeis.org/A248032), [A247937](https://oeis.org/A247937)
and the [Lucas sums draft](https://github.com/677762/sun-lucas-proof)
concern unsquared terms. The argument here does not address those questions.

Searches on 28 December 2026 for A248033, the expression with squared terms,
its divisibility condition and the related Fibonacci sequences found no
earlier solution to this question. Independent review is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the application,
Lean proof, verification script and exposition.

The original [pull request #199](https://github.com/sarveshkapre/discoveries/pull/199) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
