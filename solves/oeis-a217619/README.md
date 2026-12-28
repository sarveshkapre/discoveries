# The first multiple giving equal totients six steps apart

Let $n\ge1$ and let $p$ be the least prime not dividing $6n$. The least
positive multiple $m$ of $n$ with $\varphi(m)=\varphi(m+6n)$ is

$$m=6n(p-1).$$

Consequently [A217140](https://oeis.org/A217140) equals $6(p-1)$
and [A217619](https://oeis.org/A217619) equals $(p-1)/2$.
Since $p\ge5$ is odd, this proves the proposed divisibility of the
first quotient by 12. For example, $n=35$ has $p=11$ and the first
hit is $m=2100$, giving quotients 60 and 5.

## Proof

Write $m=kn$ and put $N=6n$. Each of 2 and 3 divides both arguments
of the original equality or neither. Multiplying both arguments by
such a prime scales both totients by the same positive factor. We can
therefore test the equivalent equality

$$\varphi(kN)=\varphi((k+6)N).$$

If every prime divisor of $u$ divides $N$, then
$\varphi(uN)=u\varphi(N)$ by repeated multiplication. Every prime
divisor of $p-1$ divides $N$ by minimality of $p$. Since $6$ also
divides $N$,

$$\varphi(6(p-1)N)=6(p-1)\varphi(N)=\varphi(6pN).$$

The point of taking the *first* missing prime is a sharp bound before
that hit. For $0<t<6p$ we claim

$$\varphi(tN)=(t-d)\varphi(N)\qquad\text{for some }0\le d\le5.$$

Use $d=0$ if all prime divisors of $t$ already divide $N$. Otherwise
choose a prime $q\mid t$ missing from $N$. Then $q\ge p$ and
$d=t/q<6$. Every prime factor of $d$ divides $qN$. Indeed the only
possible exception to dividing $N$ is 5, in which case $d=p=5$ and
$5q<30$ forces $q=5$. In all cases

$$\varphi(tN)=d\varphi(qN)=d(q-1)\varphi(N)=(t-d)\varphi(N).$$

For $k<6(p-1)$, both arguments are in range and
$\varphi(kN)\le k\varphi(N)<(k+1)\varphi(N)\le\varphi((k+6)N)$.
Thus the displayed hit is the first one.

## Sources and attribution

Michel Marcus and Jonathan Sondow recorded
[the original least-multiple sequence on October 1, 2012](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A217/A217140.seq).
Sondow and Marcus posed the divisibility question in
[the normalized entry on October 9, 2012](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A217/A217619.seq).
The general equal-totient problem is studied by
[Graham, Holt and Pomerance](https://www.math.dartmouth.edu/~carlp/phi.pdf)
and [Ford](https://arxiv.org/abs/2002.12155).
Here the shift and the required divisor are tied to the same $n$.
The comparison found no earlier determination of this minimum.
Historical priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the
argument, formalized it in Lean, prepared the exposition and ran the
checks. The two normalizations express one result.

## Reproduction

Run in this directory with the pinned toolchain and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_minima.py
```

[The Lean file](A217619.lean) uses Mathlib's `Nat.totient`.
`EqualTotients.minimum` proves positivity, divisibility by $n$, the
equality and minimality. `EqualTotients.quotients` proves both quotient
identities and divisibility by 12 for any least witness.
Both targets replayed with `propext`, `Classical.choice` and `Quot.sound`.

The Python check tabulates totients and scans multipliers from one
upwards for $1\le n\le10000$. It also accepts the downloaded
[Marcus table](https://oeis.org/A217140/b217140.txt) and
[normalized terms](https://oeis.org/A217619/b217619.txt). Running
`python3 check_minima.py --a217140 b217140.txt --a217619 b217619.txt`
matched all 1,000 and 87 available values respectively. These finite
checks are independent of the proof.

The original [pull request #178](https://github.com/sarveshkapre/discoveries/pull/178) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
