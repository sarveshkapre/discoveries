# Two Eulerian triangles with the same row recurrence

R. J. Mathar proposed the same fourth-order recurrence on 16 June 2015 in Roger L. Bagula’s [A176488](https://oeis.org/A176488) and [A176489](https://oeis.org/A176489). Both proposals hold for every $n\ge4$. We give a shorter third-order recurrence and classify **all** rational polynomial recurrences of order at most three on any tail of either sequence. The shorter relation necessarily degenerates at its first step.

## The two rows

Use zero-based indices $0\le k\le n$. Write $E_k$ for [A008292](https://oeis.org/A008292) at $(n+1,k+1)$, the number of permutations on $n+1$ letters with $k$ descents. (Complementing the letters interchanges rises and descents.) The common ingredient [A176487](https://oeis.org/A176487) has cells $U_k=\binom nk+E_k-1$. The two triangles have cells $V_k=E_k+U_k-1$ and $W_k=U_k+V_k-1$ respectively.

Every permutation lies in exactly one descent class. Summing the cells therefore gives the two row sums

$$
v_n=2(n+1)!+2^n-2(n+1),\qquad
w_n=3(n+1)!+2\cdot 2^n-4(n+1).
$$

## The source recurrence

For either $s=v$ or $s=w$, Mathar's proposed relation is

$$
\begin{aligned}
0={}&(124-45n)s_n+(45n^2+127n-654)s_{n-1}\\
&+(-206n^2+227n+708)s_{n-2}+(303n^2-869n+458)s_{n-3}\\
&-2(71n-125)(n-2)s_{n-4}.
\end{aligned}
$$

Let $L_0,\ldots,L_4$ denote these coefficients in order. Each of the following is the zero polynomial, by expansion.

$$
\sum_{j=0}^4 L_j\prod_{i=0}^{3-j}(n-2+i),\qquad
\sum_{j=0}^4 L_j 2^{4-j},\qquad
\sum_{j=0}^4 L_j(n+1-j).
$$

In the first sum the product is empty at $j=4$. Multiply the first two identities by $(n-3)!$ and $2^{n-4}$ respectively. Linearity proves the proposed relation for every mixture $a(n+1)!+b2^n+c(n+1)$, including both rows.

## Why three shifts suffice and two cannot

For $n\ge0$ the same mixtures satisfy $A s_n+B s_{n+1}+C s_{n+2}+D s_{n+3}=0$ with

$$
\begin{aligned}
A&=-2(n+1)(n+2)^3,\\
B&=3n^4+21n^3+48n^2+40n+8,\\
C&=-n(n^3+9n^2+19n+12),\\
D&=n(n+1)^2.
\end{aligned}
$$

Here is a derivation that also proves minimality. Assume $abc\ne0$. First, $(n+1)!$, $2^n$ and $1$ are linearly independent over rational functions of $n$, even on any tail. After clearing denominators, suppose the coefficients are polynomials $P,Q,R$ and write $P^+=P(n+1)$.

* With $R=0$ and $Q\ne0$, eliminate $2^n$ by combining the relation and its shift. This yields $(n+2)P^+Q=2PQ^+$ on an infinite set, hence identically. The degrees differ if $P\ne0$, forcing $P=0$ and then $Q=0$. The case $Q=0$ is immediate.
* With $R\ne0$, eliminate the constant sequence by the same operation. The two-term case now forces $(n+2)P^+R=PR^+$ and $2Q^+R=QR^+$. Comparing degrees in the first and leading coefficients in the second gives $P=Q=0$, a contradiction.

Thus four polynomial coefficients $(p,q,r,d)$ give a law exactly when they annihilate each component separately. This gives three equations

$$
\begin{aligned}
p+(n+2)q+(n+2)(n+3)r+(n+2)(n+3)(n+4)d&=0,\\
p+2q+4r+8d&=0,\\
(n+1)p+(n+2)q+(n+3)r+(n+4)d&=0.
\end{aligned}
$$

Eliminate $p$ to get $nq+(3n+1)r+(7n+4)d=0$ and $(n+1)^2r+(n^3+9n^2+19n+12)d=0$. Hence $Dq=Bd$. Since $B(0)=8$ and $B(-1)=-2$, the polynomials $B,D$ are coprime. Write $d=Dz$ with $z\in\mathbb Q[n]$. Back-substitution gives $(p,q,r,d)=z(A,B,C,D)$. Conversely this tuple satisfies all three equations.

Taking $d=0$ rules out every nonzero law of order at most two. Also $d(0)=0$ in every third-order law. A fourth initial value is needed before advancing by the shorter recurrence. Mathar’s fourth-order formula has a nonzero leading coefficient everywhere on its source range.

## Verification and provenance

Run in this directory.

```sh
lake exe cache get
sh reproduce.sh
python3 check_rows.py
```

[A176488.lean](A176488.lean) formalizes the cells, the descent partition, both row sums and `BagulaRows.solution`. Theorems `independent`, `classify` and `exact_order` verify the additional classification and minimality over rational polynomial coefficients. Replay prints the axiom dependencies and runs `leanchecker`. The [separate integer check](check_rows.py) uses insertion of the largest letter, compares permutation counts through eight letters and checks both published prefixes, both row formulas and both recurrences through row 256.

The [first](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A176/A176488.seq) and [second](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A176/A176489.seq) pinned entries give the same recurrence. We treat them as one problem. The Eulerian and binomial row totals are classical. [Aijy0264561’s accepted proof](https://github.com/lefttosolve2/open-math-agents/pull/42493) concerns A176490, a different type-B triangle containing $2^n n!$ and a different fifth-order recurrence. Searches for these two entries and formulas on 28 December 2026 found no earlier proof of this shared law. Independent review pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
