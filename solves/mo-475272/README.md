# A strict inequality for four binomial sums

[Haimu Wang’s question](https://mathoverflow.net/questions/475272) of 18 July 2024 and the [clarification](https://mathoverflow.net/questions/475272#comment1235465_475272) ask for the sign of $(1)(2)-(3)(4)$. We prove it is **strictly positive for $t,j\ge2$** and zero otherwise, for all integers $t\ge0$, $1\le i\le\ell_1$ and $1\le j\le\ell_2$.

The question allows $j=1$. We use the convention that a negative lower index gives zero. Both nested sums then vanish. The isolated $\binom{-1}{0}$ in each single sum is taken as one, but its value cannot affect the answer. At $t=0$ the sums are empty. At $t=1$ and $j\ge2$ the two single sums vanish.

## Move one tail parameter to zero

Assume $t,j\ge2$. Write

$$
N=t-1,\quad p=i-1,\quad q=j-2,\quad a=\ell_1-i,\quad b=\ell_2-j+1.
$$

In particular $N,b\ge1$. For $0\le x\le N$ put

$$
P_r(x)=\binom{x+r}{r},\qquad Z_q(x)=\binom{x+q}{q+1},
\qquad K_x=P_p(x)Z_q(x).
$$

Write $A_x=P_a(N-x)$ and $B_x=P_b(N-x)$. A superscript $+$ increases the argument $N-x$ by one. Set $W_a(s)=P_q(s)\sum_{x=0}^s P_p(x)A_x$. Subtract one from each source index and interchange the sums over $0\le x\le s\le N$. The four expressions in the order Wang gives them are

$$
F_a=\sum W_a B,\quad R_a=\sum K A^+B^+,\quad
G_a=\sum W_a B^+,\quad H_a=\sum K A B .
$$

Here and below each unqualified sum runs from $0$ to $N$. The terms at zero in $F_a$ and at one in $H_a$ make the denominators below positive. We will prove

$$
\frac{G_a}{F_a}\le\frac{G_0}{F_0}
<\frac{R_0}{H_0}\le\frac{R_a}{H_a}.
$$

### The comparison rule

Write $f\preceq g$ if $D_{ij}(f,g)=f_i g_j-f_j g_i\ge0$ for every $i<j$. Expanding both products and pairing opposite indices gives

$$
(f\cdot u)(g\cdot v)-(f\cdot v)(g\cdot u)
=\sum_{i<j}D_{ij}(f,g)D_{ij}(u,v).
$$

Thus $f\preceq g$ and $u\preceq v$ give a nonnegative difference, strictly positive if both minors are positive at the same pair. Multiplication of both sequences by a common nonnegative weight preserves the order. So does taking prefix sums, since the new minor at $i<j$ is the sum of old minors at $x\le i<y\le j$.

### The first two comparisons

Since $A$ is nonincreasing, $A\preceq 1$. Weight by $P_p$, take prefixes and weight by $P_q$ to get $W_a\preceq W_0$. Also $B\preceq B^+$ strictly, because $B^+_x/B_x=1+b/(N-x+1)$ increases strictly. Apply the comparison rule to obtain the first inequality.

At $a=0$ the hockey-stick identity gives $W_0(x)=P_{p+1}(x)P_q(x)$. Cancelling factorials yields

$$
\frac{K_x}{W_0(x)}=\frac{p+1}{q+1}\frac{x}{x+p+1}.
$$

This increases strictly, so $W_0\preceq K$. Pair this with $B\preceq B^+$. Both minors are positive at $(0,1)$, proving the strict middle inequality.

### The last comparison

Use $K_0=0$ to shift the index of $R_a$ back one place. Define $Y_x=K_{x+1}$ for $x<N$ and $Y_N=0$. Then $R_a=\sum Y A B$. For $0<x<N$,

$$
\frac{Y_x}{K_x}=\left(1+\frac{p}{x+1}\right)
\left(1+\frac{q+1}{x}\right)
$$

is decreasing. At the two endpoints $K_0=0$ and $Y_N=0$ give the required signs directly. Thus $YB\preceq KB$. Pair this with $A\preceq 1$ to obtain $R_aH_0\ge R_0H_a$. This finishes the chain and the proof.

## Verification and scope

Run in this directory with Lean and Python 3 installed.

```sh
lake exe cache get
sh reproduce.sh
python3 check_sums.py
```

[MO475272.lean](MO475272.lean) uses rational arithmetic. `BinomialOrder.expression` gives all four source sums and `reindex` transports them to the comparison proof. `BinomialOrder.solution` includes the boundary cases and both directions of the equality criterion. The script prints axioms and replays the module with `leanchecker`. [check_sums.py](check_sums.py) evaluates the original one-based expressions with integer arithmetic for $0\le t\le15$, $1\le\ell_1,\ell_2\le12$ and all allowed $i,j$. It checks the two outer comparisons as well as 72,072 strict cases and 25,272 equalities.

The source was unanswered when checked on 28 December 2026. The determinant identity is the two-column Cauchy–Binet formula. The contribution here is the three comparisons for Wang’s particular sums and the equality classification. Searches by question, formula and order-polynomial context found no prior resolution. Independent review pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
