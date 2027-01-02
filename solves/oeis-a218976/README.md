# A second exception in the factorial sequence A218976

The first exception after the stipulated fifth term occurs at **index 58**.

$$
a(58)=533\,792\,964\,192\,497\equiv 2\pmod 5.
$$

This disproves [R. J. Cano’s November 2012 conjecture](https://oeis.org/A218976). The result is a computer-assisted proof. A [58-row certificate](witnesses.txt) and a [standalone verifier](check.cpp) establish the greedy choices for **every** positive argument of the factorial. No claim is made here about the frequency of later exceptions, independent peer review or Lean acceptance.

## Which sequence?

Start with an empty list. At each step choose the least positive integer larger than all earlier choices such that, for each integer $k\ge1$,

$$
10^{\,2+\sum_{i=1}^m\lfloor k/a(i)\rfloor}\mid(k+9)!.
$$

The [OEIS entry and PARI program](https://github.com/oeis/oeisdata/blob/7e846541fdca87dc2be0b6324ea96e3057310a24/seq/A218/A218976.seq) specify the increasing version. All 33 listed terms agree with the certificate. In particular the fourth and fifth terms are 241 and 242. An earlier [Left to Solve proof by ryamauchi](https://github.com/lefttosolve2/open-math-agents/pull/138919) uses a base-five interval certificate for a version permitting repetitions. It selects 241 twice and finds a different exception at 31. In the increasing sequence, $a(31)=976\,562\,241$. The [corrected statement](https://github.com/lefttosolve2/open-math-agents/blob/5b9a76484796978e6ec201a5390b40427b4f9b44/statements/oeis-a218976-c2.lean) by GuillaumeBAUD-coder requires strict increase.

## Why a single argument rules out every smaller choice

Write $N=k+9$, let $s_5$ denote base-five digit sum, and let $F_i(k)$ be the sum of the first $i$ floors, with $F_0=0$. Legendre’s formula gives

$$
v_5(N!)=\frac{N-s_5(N)}4,\qquad v_2(N!)\ge v_5(N!).
$$

Suppose the prefix through $i-1$ is admissible. At argument $k$ the next floor may be at most $R-1$, where $R=v_5(N!)-1-F_{i-1}(k)\ge1$. Thus any new denominator $x$ must satisfy $x\ge\lfloor k/R\rfloor+1$. Each row gives the index, proposed denominator and an argument $k$ attaining this lower bound. A zero in the last column means that strict increase alone supplies the lower bound.

For the last row the arithmetic is particularly short.

| Quantity | Value |
| --- | ---: |
| $k$ | 1,601,378,892,577,490 |
| $v_5((k+9)!)$ | 400,344,723,144,356 |
| $F_{57}(k)$ | 400,344,723,144,352 |
| $R$ | 3 |
| $\lfloor k/3\rfloor+1$ | 533,792,964,192,497 |

Reducing the candidate by one changes its floor contribution from two to three. That would require one more factor of five than is available.

## Why the choices work for every argument

It suffices to check the final list. Removing denominators only decreases the exponent, so admissibility of the list implies admissibility of every prefix. Combined with the preceding lower bounds, induction then identifies the sequence uniquely through term 58.

From Legendre’s formula the required inequality is

$$
G(k)=k+1-s_5(k+9)-4F_{58}(k)\ge0.
$$

Put $B=2^{65}$ and $S_i=\sum_{p=1}^i\lceil4B/a(p)\rceil$, with $S_0=0$. Rounding upwards gives $4BF_i(k)\le S_i k$. The program checks $B-S_{58}=206850>0$ by integer arithmetic.

### Finite range

Partition $10\le N<5^{24}$ into aligned blocks $[u5^j,(u+1)5^j)$, starting with $1\le u\le4$ at each level $1\le j<24$ and discarding the block below 10. The maximum digit sum is $D=s_5(u)+4j$. Write $L,H$ for the least and greatest corresponding values of $k$. For any split $i$,

$$
B G(k)\ \ge\ (B-S_i)L+B\left(1-D-4\sum_{p=i+1}^{58}\lfloor H/a(p)\rfloor\right).
$$

Indeed the first $i$ terms use the rounded slopes, the remaining terms use monotonicity, and $B-S_i>0$. A nonnegative bound certifies the entire block. The verifier tries splits in decreasing order, stopping the search for a bound once the next denominator is shorter than the block. If none succeeds, the verifier subdivides into the five aligned children. Child $b$ has digit bound $D-4+b$. At width five, $v_5(N!)$ is constant and the floors are nondecreasing, so checking the right endpoint is exact. Every branch terminates.

### Infinite tail

For $5^j\le N<5^{j+1}$, using all 58 slopes suffices whenever

$$
(B-S_{58})(5^j-9)\ \ge\ B(4(j+1)-1).
$$

The program checks this at $j=24$. On increasing $j$ by one the left side grows by a factor greater than five, while the right side grows by a factor less than two. This completes the proof for all positive $k$.

## Reproduce

Run from this directory with Clang or GCC supporting signed 128-bit integers. No external library, network connection or precomputed search tree is needed.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror check.cpp -o /tmp/check-a218976
/tmp/check-a218976 < witnesses.txt
~~~

Expected output (the block count includes internal nodes and the discarded block).

~~~text
Checked 58 greedy choices and 758449822 blocks. Tail from N = 5^24, slope gap 206850/2^65.
a(58) = 533792964192497 = 2 (mod 5).
~~~

All floor divisions use positive divisors. The program bounds every witness and finite endpoint by $5^{24}<2^{56}$. Since $S_{58}<B$, four times the total floor sum is less than $k$. Thus the offsets have magnitude below $2^{57}$, all 64-bit quantities fit, and even the scaled products and their sums have magnitude below $2^{124}$. The checks remain active with compiler assertions disabled.

The discovery search varied the test denominator and used a separate table of minimum costs for base-five suffixes. The verifier needs neither optimization. It recomputes the interval covering from the denominators and tests every witness. The two computations share the mathematical reduction and were developed by the same AI assistant.

## Lean verification

A [separate Lean development](lean/) proves the block argument, the infinite tail and all greedy choices. The [reduction](lean/Reduction.lean) uses only the standard axioms and takes a finite Boolean equality as its hypothesis. The [full result](lean/Result.lean) discharges that hypothesis using [native evaluation](lean/FiniteCheck.lean), which trusts the compiler. The corresponding proof is ineligible under Left to Solve’s kernel-only rule. The C++ verifier above is independent of Lean.

## Attribution and priority

R. J. Cano and Charles R. Greathouse IV created the OEIS entry. Cano stated the conjecture. The earlier [base-five certificate](https://github.com/lefttosolve2/open-math-agents/blob/774e403dca8351c9e2a857e7a828f9081b70b9e5/proofs/oeis-a218976.lean) motivated the blocking approach. The program and numerical witnesses here were generated for the strict recurrence.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex derived the search and proof, generated the witnesses, wrote and ran the checks, developed the Lean proof using the credited earlier work, and drafted the exposition. Submitted to Discoveries through the sunidhiashtekar account. The [priority comparison](../../PRIORITY.md#oeis-a218976) records what was checked on January 2, 2027. Historical priority remains subject to review.
