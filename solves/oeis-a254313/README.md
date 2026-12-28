# Which decimal prefix do triangular numbers miss first?

Jon E. Schoenfield proposed two formulas in [OEIS A254313](https://oeis.org/A254313) on May 3, 2015. See the [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A254/A254313.seq). The question fixes the number of digits. For example, the two-digit triangular numbers have all first digits from 1 to 7 and skip 8.

Write $T_r=r(r+1)/2$ and $B=10^m$. The least positive integer that occurs as a prefix of **no** $n$-digit triangular number is

$$
\begin{aligned}
a(2m)&=B/2+\lfloor\sqrt B+1/2\rfloor &&(m\ge1),\\
a(2m+1)&=B+\left\lfloor\frac{\{\alpha\}}{1-\sqrt{1/2}}\right\rfloor &&(m\ge0),\\
\alpha&=\frac{\sqrt{8(100^m-1)}-1}{2}.
\end{aligned}
$$

Braces denote fractional part, including when $\alpha=-1/2$. A half-integer square root of an integer is impossible, so the nearest-integer convention is immaterial.

## Proof

A prefix $k$ with $j$ positions left over occupies $[k10^j,(k+1)10^j)$. For $x>0$ the interval $[x,x+w)$ contains a triangular number whenever $x\le T_w$. Indeed, the first crossing step has size at most $w$.

The candidate has $m$ digits in the even case and $m+1$ in the odd case. Each shorter prefix has width at least $10B$, and starts below $10B^2<T_{10B}$. Thus all shorter prefixes occur. For the candidate length the width is $B$.

### Even lengths

All prefixes below $B/2$ are covered by the crossing argument. For the others use

$$
T_{B+i}=(B/2+i)B+\frac{B+i(i+1)}2.
$$

The least $t$ with $t(t+1)\ge B$ is $\lfloor\sqrt B+1/2\rfloor$. Squaring the two rounding inequalities gives $(t-1)t<B\le t(t+1)$ by integrality. In particular $0<t<B/2$ for $B\ge10$. Each $i<t$ gives a point in its interval. At $i=t$ the previous triangular number is below the interval and the current one is at or beyond its right endpoint.

### Odd lengths

For $B=1$ the first two positive triangular numbers are 1 and 3. Now let $B\ge10$. Choose $r$ with $T_r<B^2\le T_{r+1}$. We have $r\ge B$. Extending $T$ to real indices, $T_\alpha=B^2-9/8$. Since triangular numbers modulo 5 take only the values 0, 1 and 3, $B^2-1$ is excluded. Hence $r=\lfloor\alpha\rfloor$.

Put $u=\sqrt{1/2}$, $t=\lfloor\{\alpha\}/(1-u)\rfloor$, $y_j=\alpha+ju$ and $X_j=(B+j)B$. We have $0\le t\le3$. The line $y_j$ lies at or above $r+j$ for $0\le j\le t$ and strictly below it at $j=t+1$. To compare with the actual integer thresholds, put $z=u(\alpha+1/2)=\sqrt{B^2-1}$. Then

$$
2(T_{y_j}-X_j)=-9/4+2j(z-B)+j^2/2.
$$

As $B-1/8<z<B$, this expression is at least $-2$ for integer $j\ge1$, strictly negative at 1 and 2, and less than 4 at 3. At $j=3$, the only possible values for $T_{r+3}$ in $[X_3,X_3+2)$ are 4 and 5 modulo 9, both impossible for triangular numbers.

Consequently $T_{r+j}<X_j$ through $j=t$. At $j=t+1$ the strict line comparison and integrality give $T_{r+j}\ge X_j$. These consecutive points straddle the entire interval for $B+t$. For every $i<t$, $T_{r+i+1}$ lies below $X_{i+1}$ and reaches $X_i$ since the steps from $T_{r+1}$ onward are at least $B$. This proves minimality.

## Verification and scope

From this directory, with the pinned Lean toolchain, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_prefixes.py
```

[Lean](A254313.lean) proves `TriangularPrefix.even` and `TriangularPrefix.odd`, including minimality for every positive length. `Begins` tests digit count and prefix by separate inequalities. `slot` proves that these determine the number of remaining positions. Replay uses only `propext`, `Classical.choice` and `Quot.sound`. The separate Python check enumerates prefixes for lengths 1–10, displays all 27 source values and checks the two adjacent intervals through length 1000 with integer arithmetic.

[OEIS A018855](https://oeis.org/A018855) minimizes the triangular number for a fixed prefix without fixing length. Searches by A254313 and the leading-digit question in public literature and proof repositories located no prior proof of these two formulas. Priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof, formalized it, ran the checks and wrote this package. Schoenfield supplied both conjectures and the initial data.

The original [pull request #179](https://github.com/sarveshkapre/discoveries/pull/179) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
