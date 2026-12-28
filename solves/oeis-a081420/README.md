# The coefficient of a periodically forced Fibonacci recurrence

Benoit Cloitre’s [A081420, April 20, 2003](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A081/A081420.seq) asks about the limiting coefficient for

$$f_1=f_2=1,\qquad f_k=f_{k-1}+f_{k-2}+(k\bmod n)\quad(k\ge3).$$

Write $\phi=(1+\sqrt5)/2$, $\psi=1-\phi$, and take $F_1=F_2=1$ for the ordinary Fibonacci sequence.

**Theorem.** For every $n\ge3$, exactly one real $r$ makes $f_k-\lfloor rF_k\rfloor$ eventually periodic. It is

$$r_n=\phi+4-\frac{n\phi^3}{\phi^n-1}.$$

The remainder has eventual period $2n$, possibly smaller. In particular **$r_n\to(9+\sqrt5)/2$**, with exact error $n\phi^3/(\phi^n-1)$.

## Which root?

The entry also describes a quadratic using unsigned triples. The printed conventions cannot all hold together. For example, at $n=2$ the displayed equation $X^2-X+1=0$ has no real root. At $n=3$ Cloitre’s worked example uses $(9-\sqrt5)/4$, the *smaller* root of $4X^2-18X+19$, and the recurrence agrees with that example.

The recurrence gives an unambiguous coefficient. Its natural signed quadratic is obtained by multiplying $(X-r_n)$ by its conjugate, then clearing denominators and dividing out the content. For $n\ge3$ the conjugate is

$$s_n=\psi+4-\frac{n\psi^3}{\psi^n-1}<4.$$

Since $r_n$ tends to a value above four, it is eventually the largest positive root of this quadratic as well. The signed triples for $AX^2-BX+C$ reproduce every printed magnitude through $n=16$, with $C$ negative at $2,15,16$. Thus the proof resolves the recurrence limit and its signed quadratic interpretation. A literal all-positive coefficient convention fails at the displayed indices. Those discrepancies are part of one result.

## Proof

Use the expanding component $H_k=f_{k+1}-\psi f_k$. The identities $\phi+\psi=1$ and $\phi\psi=-1$ give

$$H_1=\phi,\qquad H_{k+1}=\phi H_k+((k+2)\bmod n).$$

Before the first wrap, induction gives $H_k+(k+3)\phi+1=(\phi+4)\phi^k$ for $1\le k\le n-2$. The next three inputs are $0,1,2$. Hence $H_{n+1}=\phi^3H_{n-2}+\phi+2$, and substitution yields

$$H_{n+1}-H_1=(\phi+4)(\phi^{n+1}-\phi)-n\phi^4=r_n(\phi^{n+1}-\phi).$$

For later indices the forcing cancels in the difference of blocks, so $H_{k+n}-H_k=r_n(\phi^{k+n}-\phi^k)$. Because $F_{k+1}-\psi F_k=\phi^k$, putting $E_k=f_k-r_n F_k$ gives

$$E_{k+n}-E_k=\psi^{k-1}(E_{n+1}-E_1).$$

Thus $E_k=u_k+\psi^{k-1}d$ with $d=(E_{n+1}-E_1)/(\psi^n-1)$ and $u_{k+n}=u_k$. The desired integer is $\lceil E_k\rceil$. On each residue class modulo $2n$ the perturbation tends to zero from a fixed side or vanishes. Even when $u_k$ is an integer the eventual ceiling is determined. It is $\lfloor u_k\rfloor+1$ for a strictly positive perturbation and $\lceil u_k\rceil$ otherwise. Finitely many classes give one common cutoff.

Any coefficient with an eventually periodic integer remainder has bounded real error on a tail. Two such coefficients therefore differ by at most a constant divided by $F_k$, proving uniqueness. Finally $n/\phi^n\to0$, giving the stated limit.

For completeness $n=1$ gives the unforced coefficient 1. At $n=2$ the two inputs are 1 and 0, so $H_3-H_1=\phi^3=\phi(\phi^3-\phi)$. The same block argument gives coefficient $\phi$. Neither small case affects the limit.

## Verification and attribution

Run these commands here with the pinned Lean toolchain and Python 3.9 or later.

```sh
lake exe cache get
sh reproduce.sh
python3 check_coefficients.py
```

[The Lean proof](A081420.lean) uses index $k$ for the source’s $k+1$. `ForcedFibonacci.expansion` gives the real decomposition, `periodic` checks eventual integer periodicity, `characterization` proves the equivalence for every real coefficient, and `cloitre` proves the limit. `larger_root` checks the eventual root choice for the signed quadratic. Kernel replay passed with only the standard axioms. The small cases and comparison with printed triples are separate from these theorems.

The [independent check](check_coefficients.py) works in $\mathbb Z[\phi]$ with integer square roots for floors. It compares the triples for $2\le n\le16$, reproduces the $n=3$ example and checks four late blocks for every $2\le n\le128$.

Cloitre supplied the recurrence, the $n=3$ example and the proposed limit. Public searches on December 28, 2026 by identifier, forcing rule, constants, quadratic data and author found no earlier proof for this question. The related [A001350](https://oeis.org/A001350) concerns the leading coefficient. Mathlib supplies the classical Fibonacci identities. Independent review pending. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
