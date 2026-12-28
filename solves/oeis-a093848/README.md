# The square-root deficit in Cloitre’s parity runs

[Benoit Cloitre’s question](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A093/A093848.seq) asks whether the exponent in $a(n)=2n-c n^b+o(n^b)$ for [A093848](https://oeis.org/A093848) might be $2-\varphi$. In fact

$$\sqrt n\le 2n-a(n)\le\sqrt n+6n^{1/4}\qquad(n\ge1).$$

Thus **$b=1/2$ and $c=1$** for a nonzero leading correction. There is also a convergent series of smaller powers giving a bounded absolute error.

## The run number is exactly the deficit

Use the strictly increasing interpretation in the entry’s terms. Starting at 1, take a run of odd numbers of length $a(1)$, then a run of even numbers of length $a(2)$, and so on. Let $r(n)$ be the index of the run containing position $n$ and let $E_k$ be the end of run $k$, with $E_0=0$.

The least possible increment is 2 inside a run and 1 at a change of parity. There are exactly $r(n)-1$ changes before or at position $n$. Consequently

$$a(n)=2n-r(n),\qquad E_k=k(k+1)-\sum_{j=1}^k r(j).$$

There is no circular choice. When deciding $a(n)$, the earlier endpoints determine $r(n)$ by counting how many are below $n$ and adding one. Indeed $r(n)\le n$, so $a(n)\ge n$ and adding the new run can only advance the endpoint. These rules also prove lexicographic minimality. Any competitor agreeing up to $n$ has the same endpoints through run $n$, hence the same required parity at the next position. It cannot choose a smaller increasing value there.

## Inverting the endpoints

Put $k=r(n)$ and $s=\sqrt n$. Since $j\le a(j)\le 2j-1$, we have $k(k+1)/2\le E_k\le k^2$. Using $E_{k-1}<n\le E_k$ and $k\le n$ gives $s\le k\le 2s$.

Now $0\le E_k-n\le2k$ and $\sum_{j=1}^k r(j)\le k r(k)$. The endpoint identity implies

$$k^2-n\le k(1+r(k)),\qquad
0\le k-s\le1+r(k)\le3\sqrt{k}.$$

This proves the stated uniform estimate and the limit.

## A bounded-error expansion

Define $\alpha_1=1/2$, $\alpha_{j+1}=\alpha_j/2$, $c_1=1$ and $c_{j+1}=c_j/(2+2\alpha_j)$. Then for all $n\ge1$,

$$\left|2n-a(n)-B(n)\right|\le18,\qquad
B(x)=\sum_{j=1}^{\infty}c_jx^{\alpha_j}
=\sqrt{x}+\frac{x^{1/4}}3+\frac{2x^{1/8}}{15}+\cdots.$$

Here is why the errors stay bounded even as more terms are retained in the series. Since $c_j\le2^{1-j}$, the series converges uniformly on compact intervals of $[0,\infty)$ and $B(k)\le2\sqrt k$ for $k\ge1$. Write $A(t)=t^{-1}\int_0^t B(x)\,dx$ for $t>0$. Integrating term by term gives $B(n)=s+A(s)/2$.

For a function $u$ define the residual at $n$ by

$$D_u(n)=2k(u(n)-s)-\sum_{j=1}^k u(j).$$

The identity $2k(k-s)=k^2-n+(k-s)^2$ gives $D_r(n)=E_k-k-n+(k-s)^2$, so $|D_r(n)|\le10k$. For $B$, monotonicity bounds the right sum minus the integral by $B(k)$. Also

$$0\le k(A(k)-A(s))=\int_s^k(B(x)-A(s))\,dx
\le(k-s)B(k).$$

Thus $|D_B(n)|\le(1+k-s)B(k)\le8k$. Let $M$ be the maximum of $|r-B|$ through any finite index. At a maximizing position $n$ all arguments $j\le k$ are within that same prefix. Subtracting the two residual identities gives $2kM\le18k+kM$, hence $M\le18$.

## Verification and comparison

```sh
lake exe cache get
sh reproduce.sh
python3 check_parity.py
```

[Lean](A093848.lean) constructs the sequence, proves the run condition and earliest choice, the endpoint identity, uniform fourth-root bound and normalized limit. It also proves the residual bound for $r$ and the comparison principle `stability`. The series and integral estimate for $B$ above are a written extension. The replay prints the axiom sets and runs `leanchecker`. [The separate check](check_parity.py) generates parity runs directly through a million positions and reconstructs the indices by binary search. For the tabulated comparison, pass [T. D. Noe’s table](https://oeis.org/A093848/b093848.txt) as a local filename. The displayed series samples are numerical diagnostics only.

Cloitre posed the question in May 2004. R. J. Mathar corrected terms starting at 52 in 2010. In the [ordinary Golomb sequence](https://oeis.org/A001462), a run repeats a value instead of stepping through a parity class. Searches on 28 December 2026 by identifier, parity runs, endpoint prefixes and self-describing sequences found no earlier solution of this exponent question. Independent review and historical priority remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks. The endpoint-list implementation adapts the construction in [our spaced Golomb submission](https://github.com/sarveshkapre/discoveries/pull/213).
