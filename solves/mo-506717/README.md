# Counting with divisors by two finite cancellations

**Yes.** T. Amdeberhan asked [MathOverflow 506717](https://mathoverflow.net/questions/506717) on 6 January 2026. Set $N=4r-1$ for $r\ge1$. For $s=1,3$, let $L_s$ consist of positive odd $u,v$ and nonnegative $a,b$ satisfying

$$
N=uv+u(4a+s)+v(4b+s).
$$

Here $L_3$ is the second set in the question. Write $\chi(j)=1$ for $j\equiv1\pmod4$ and $\chi(j)=-1$ for $j\equiv3\pmod4$. Then

$$
|L_1|-|L_3|=-\sum_{d\mid N}\chi(d)\frac{d+1}{2}.
$$

For example $r=4$ gives $11-5=6$. The two divisor sums separately are $10$ and $4$. The proof keeps the signs throughout.

## Put both sets in one family

Let $T$ consist of positive quadruples $(x,y,z,w)$ satisfying

$$
xy+zw=N,\qquad x,y,w\text{ odd},\quad z\text{ even}.
$$

Give each tuple weight $\chi(y)$. Write $[P]$ for the total weight of the part of $T$ satisfying $P$. The substitution

$$
(x,y,z,w)=(v,4b+s,v+4a+s,u)
$$

identifies the difference in question with $[x<z]$. To invert it, note that $z-x\equiv y\pmod4$. Indeed, $zw\equiv z$ since $w$ is odd. If $z\equiv0$ then $xy\equiv3$ and $y\equiv-x$. If $z\equiv2$ then $xy\equiv1$ and $y\equiv x\equiv 2-x$. Thus both positive residuals determine the same $s$, and division by four recovers $a,b$ uniquely.

## First cancellation

On $y>w$ use the involution

$$
(x,y,z,w)\longmapsto(w,x+z,y-w,x).
$$

The new second coordinate exceeds the fourth. The equation is unchanged, and $y(x+z)=N+z(y-w)\equiv3\pmod4$ since both factors in the extra product are even. Hence the signs reverse and $[y>w]=0$.

## Two changes of variables

Let $E$ consist of positive $(a,b,c,d)$ satisfying $ab+cd=N$ with $a,b$ odd and $c,d$ even. Weight it by $\chi(b)$. Its total is zero, since $ab\equiv3\pmod4$ and exchanging $a,b$ reverses the sign.

The following maps cover the two complementary parts of $E$. The inputs on the left are counted separately.

| Part of $T$ | Image $(a,b,c,d)$ | Part of $E$ | Inverse $(x,y,z,w)$ |
|---|---|---|---|
| $x>z$ | $(x-z,y,z,w+y)$ | $b<d$ | $(a+c,b,c,d-b)$ |
| $y<w$ | $(y,x+z,w-y,z)$ | $b>d$ | $(b-d,a,d,c+a)$ |

The inequalities ensure positivity and the displayed inverses verify bijectivity. The first preserves the sign. The second reverses it because $\chi(y)=\chi(a)=-\chi(b)$. Thus $[x>z]-[y<w]=0$. Since $x$ and $z$ have opposite parity, the two cancellations give

$$
[x<z]=[y=w]+[y<w]+[y>w]-[x>z]=[y=w].
$$

## The surviving diagonal

On the diagonal $(x+z)y=N$. Only now do divisors enter. For each $d=x+z$ dividing $N$, there are $(d-1)/2$ positive even choices of $z<d$. They all have weight $\chi(N/d)$. Complementary divisors have opposite signs, so $\sum_{d\mid N}\chi(N/d)=0$. Adding this zero gives

$$
[y=w]=\sum_{d\mid N}\chi(N/d)\frac{d-1}{2}
=\sum_{d\mid N}\chi(N/d)\frac{d+1}{2}
=-\sum_{d\mid N}\chi(d)\frac{d+1}{2}.
$$

## Relation to earlier work

Amdeberhan's [earlier question](https://mathoverflow.net/questions/504290) of 25 November 2025 asks the same coefficient question. Expanding its double series at $q^{2r}$ gives $2n(2i-1)+(2k-1)(2j-1)=4r-1$ with positive indices and $k\le n$, weighted by $(-1)^{j-1}$. Taking $(x,y,z,w)=(2k-1,2j-1,2n,2i-1)$ gives exactly $[x<z]$.

[Carlo Beenakker](https://mathoverflow.net/a/504344) evaluated the single series. Peter Taylor identified [A053091](https://oeis.org/A053091) and recorded the divisor formula. The earlier comments discuss an attempted derivation with a disputed divisibility step. The cancellation above establishes the double-series side directly. It makes no assertion about a bijection with honeycomb polyominoes.

As of 28 December 2026 the later question had no posted answer or comment. Searches by both question numbers, titles, A053091 and alternating divisor sums found no prior proof of this step. The [Cui–Kumar–Singh double Lambert result](https://arxiv.org/abs/2605.21163) concerns a different coefficient identity for the ordinary divisor sum. Priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.

## Reproduction

Run in this directory with the pinned Lean toolchain and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_divisors.py
```

[The Lean proof](MO506717.lean) starts from the two unrestricted subtypes `OddDivisors.L`. Theorems `finite_L` and `signed_count` handle finiteness and the first substitution. Theorems `cancel_above` and `diagonal` prove the cancellations, and `amdeberhan` gives the original difference of cardinalities with both divisor weights intact. The series interpretation is explained above. [Check.lean](Check.lean) reports axioms, followed by kernel replay.

[The independent script](check_divisors.py) enumerates the original parameters for $1\le r\le1000$, expands the double series for $1\le r\le150$ and compares a separate divisor sieve with the SHA-256 of [Paolo Xausa's table](https://oeis.org/A053091/b053091.txt) after normalizing to a single final newline. For direct comparison supply the table path as an argument.
