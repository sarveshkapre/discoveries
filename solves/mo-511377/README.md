# Every maximum of $(2+x+x^2)^n$

For the [question by moshnzinc, May 17, 2026](https://mathoverflow.net/questions/511377),
let $p_k$ be the coefficient of $x^k$ in $(2+x+x^2)^n$. The maximizing indices are

$$
M_n=\begin{cases}
\{0\}&n=1,\\
\{2\}&n=2,\\
\{2,3\}&n=4,\\
\{\lfloor(3n+1)/4\rfloor\}&n=3\ \text{or}\ n\ge5.
\end{cases}
$$

In particular the one tie in positive rows is the one seen in row four.
[MO511377.lean](MO511377.lean) proves the two-way membership statement
for actual polynomial coefficients, for every positive $n$ and every
index from zero through $2n$.

## An induction that locates the peak

Pad each row by zeros. Let $q_k$ denote the next row. Multiplication
and differentiation give

$$
\begin{aligned}
q_k &= 2p_k+p_{k-1}+p_{k-2},\\
kq_k &= (n+1)(p_{k-1}+2p_{k-2}),\\
(2n+2-k)q_k &= (n+1)(4p_k+p_{k-1}).
\end{aligned}
$$

Let $m=\lfloor(3n+1)/4\rfloor$, $A=p_m$, $B=p_{m-1}$,
$H=2n-m+1$, and $\delta=3n-4m$. Track the scaled drop
$X=100H(A-B)/A$. For $n\ge8$ the induction asserts that the row rises
strictly to $m$, falls strictly afterwards within its support, and
$L<X<U$ in the indicated interval.

| $n\bmod 4$ | $\delta$ | $L$ | $U$ | Next center |
| --- | ---: | ---: | ---: | --- |
| 0 | 0 | 47 | 60 | $m+1$ |
| 1 | −1 | 1 | 13 | $m$ |
| 2 | 2 | 139 | 150 | $m+1$ |
| 3 | 1 | 93 | 105 | $m+1$ |

The base row $n=8$ has $m=6$, $A=10864$ and $B=10304$.
The lower endpoint ensures both central comparisons. Indeed $X>0$
gives $B<A$, and the first two identities give

$$2(m+1)(A-p_{m+1})=(1-\delta)A+H(A-B)>0$$

because $X>100(\delta-1)$.

### Transport of the interval

Write $E_v=100H(A-B)-vA$ and use primes for the next row at the
next center. Only multiplication is needed to prove the signs of
$E'_t$ at the two new endpoints.

When the center **moves**, the two derivative identities give
$(m+1)A'=(n+1)(A+2B)$ and $(H+1)B'=(n+1)(4A+B)$. With
$T=100(H+1)-t$, $D=2T-100(m+1)$, put
$F=100H(3T-500(m+1))-vD$. Substitution gives

$$100H(m+1)E'_t=(n+1)(FA-DE_v).$$

When the center **stays**, $(H+1)A'=(n+1)(4A+B)$ and
$2(H+2)B'=7(n+1)B+mA'$. With $T=100(H+2)-50m-t$,
$D=350(H+1)-T$, put $F=100H(5T-350(H+1))+vD$. Now

$$100H(H+1)E'_t=(n+1)(FA+DE_v).$$

In both cases $D>0$. Use $v=U,L$ respectively at the new lower
and upper endpoints in the moving case, and $v=L,U$ in the stationary
case. To check the signs by hand set $n=8+4j+i$ with $0\le i<4$.

| $i$ | $F$ at new lower endpoint | $F$ at new upper endpoint |
| --- | ---: | ---: |
| 0 | $4820+6500j$ | $-11578-2400j$ |
| 1 | $9639+3900j$ | $-12550-6800j$ |
| 2 | $7300+5500j$ | $-17610-4800j$ |
| 3 | $6870+6000j$ | $-22740-5100j$ |

Thus $E'_t$ has the required sign in each case. These are the
identities `moving` and `stationary` and the inequalities `step0` through
`step3`. The proof uses exact integer arithmetic.

### From the two comparisons to the entire row

The new center is positive since its convolution includes $A$.
The new interval therefore proves the comparisons with its two
neighbors. For differences ending at indices $k\le m$, convolution
preserves the old increasing signs. For $k\ge m+3$ it preserves
the decreasing signs. In each case at least one contributing
difference is strict within the new support.

If the center moves, this covers everything. If it stays, one extra
comparison at $m+2$ is needed. Here $\delta=-1$, $X<13$ and $H\ge m+1$,
so the central identity gives $p_{m+1}<B$. Therefore

$$q_{m+2}-q_{m+1}=2p_{m+2}-p_{m+1}-B<0.$$

This closes the induction. The positive rows below eight are checked
exactly, including the two equal coefficients 56 in row four.

## Earlier work and scope

The question supplies the prediction through $n=1000$.
[Sandipan Dey's answer](https://mathoverflow.net/a/511382) gives the
differentiated recurrence and the difference convolution. The concluding
rounding rule there would select index 5 for $n=6$, where the coefficients
at 4 and 5 are 780 and 732. The kernel $(2,1,1)$ also fails the
order-two minor test $1^2\ge2\cdot1$. The proof above requires no
variation-diminishing assumption. The questioner
[observed a route to unimodality](https://mathoverflow.net/questions/511377/#comment1333665_511382)
by grouping log-concave rows. Unimodality alone leaves the exact index
and possible ties to determine. [OEIS A084600](https://oeis.org/A084600)
tabulates the reversed rows.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the
interval induction and wrote and checked the formalization, exposition
and code. No earlier complete determination was found in the comparison.
Independent review and historical priority remain open.

## Reproduction

Run in this directory with the pinned Lean toolchain and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_modes.py
```

`TrinomialPeak.coeff_eq` connects the recurrence to polynomial coefficients.
`TrinomialPeak.maxima` proves exactly the displayed maximizing sets.
Kernel replay reported only `propext`, `Classical.choice` and `Quot.sound`.
The Python script checks all maximizing indices through row 2000, the
strict shape and intervals from row eight, and a separate multinomial
expansion through row 40.

The original [pull request #177](https://github.com/sarveshkapre/discoveries/pull/177) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
