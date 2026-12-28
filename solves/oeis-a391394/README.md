# Doubling a Hanoi peg code changes its rank by a shifted ceiling

On 13 February 2026 Ivan N. Ianakiev suggested in Jeffrey Shallit’s [A391394](https://oeis.org/A391394) that $A391394(A184732(n))=2A165404(n-1)$ for every $n\ge1$. The [proposed position](https://oeis.org/A184732) is $\lfloor n\varphi-1/4\rfloor$, where $\varphi=(1+\sqrt5)/2$.

At **$n=36$** it gives 57. But $A391394(57)=513$ and $2A165404(35)=2\cdot258=516=A391394(58)$. We prove the exact replacement

$$
A391394\big(\lceil 2+(n-2)\varphi\rceil\big)=2A165404(n-1)\qquad(n\ge1).
$$

The proposed position is one too small for every $n=F_{2m+9}+2$, $m\ge0$, with $F_0=0,F_1=1$.

## Which codes can appear?

Disk $i$, starting with the smallest at zero, contributes $2^i$ on its peg. The infinite optimal transfer starts on peg 1 and moves the smallest disk to peg 2. The first $2^k-1$ moves are the transfer of $k$ disks to peg 2 for odd $k$ and peg 3 for even $k$. See [Allouche and Shallit, `1](https://cs.uwaterloo.ca/~shallit/Papers/hh.pdf) and the move-by-move entries [A392655](https://oeis.org/A392655) and [A392654](https://oeis.org/A392654).

Let $S_k$ be the set of possible codes on a destination peg during this finite transfer, including time zero. A source peg has the same set by reversal. The spare peg has set $S_{k-1}$ for $k\ge1$, as it is first the destination and then the source of the smaller tower. Splitting at the largest move gives

$$
S_0=\{0\},\quad S_1=\{0,1\},\qquad
S_k=S_{k-2}\ \sqcup\ (2^{k-1}+S_{k-1})\quad(k\ge2).
$$

All codes in $S_k$ are below $2^k$. The displayed union places the entire first block before the second, so $|S_k|=F_{k+2}$. Along each parity every set is an initial segment of the next. The odd union is the set for peg 2, the even union for peg 3. In particular a rank computed in the appropriate finite set survives all later moves.

### Matching the original definition of A165404

[Antti Karttunen’s A165404](https://oeis.org/A165404) originally selects the zeros of the top row of [A163898](https://oeis.org/A163898). Zero distance at $(0,x)$ means equality of the [Hilbert index](https://oeis.org/A163357) and the [bit-interleaved index](https://oeis.org/A054238). Shallit also identifies these $x$ with the peg-2 codes. Here is a direct check.

Take an odd-order Hilbert square so the initial direction is rightwards. Compare its base-four index word with the binary digits of $x$ read as base-four digits, retaining leading zeros. For a square of order $k$, the agreement sets on the two axes, each compared to this same word, are $S_k$ for $(0,x)$ and $S_{\max(k-1,0)}$ for $(x,0)$. Indeed in the lower half of the coordinate range the leading zero interchanges axes. In the upper half, $(0,x)$ gives leading digit one and continues on that axis after removing the high bit, while $(x,0)$ gives digit three and cannot agree. This proves both claims by induction from the one-point square. Increasing the order by two adds two common zeros and swaps twice, leaving agreement unchanged.

## How ranks transform

Write $r_k(x)$ for the zero-based rank of $x$ in $S_k$. The block recursion gives $2x\in S_{k+1}$ whenever $x\in S_k$, by induction. For $\psi=1-\varphi$ put

$$
e_k(x)=r_{k+1}(2x)-\varphi r_k(x).
$$

In the low block $e_k(x)=e_{k-2}(x)$. In the high block,

$$
e_k(2^{k-1}+y)=e_{k-1}(y)+F_{k+1}-\varphi F_k=e_{k-1}(y)+\psi^k.
$$

The crucial bound is that **both** $e_k(x)$ and $e_k(x)-\psi^k$ belong to $I=[1-\varphi,2-\varphi]$ for $k\ge2$.

* For $k=2$, the pairs of ranks are $(0,0),(1,2),(2,3)$. For $k=3$ they are $(0,0),(1,1),(2,3),(3,5),(4,6)$. Substitution gives the bound.
* In the low block the first value is unchanged. The second lies between the two old values because $0<\psi^2<1$.
* In the high block the second value is the old first value. The first lies between the two old values because $0<-\psi<1$.

For odd $k$, $\psi^k<0$, so the upper endpoint for $e_k$ is strict. The low-block inclusion from $k=1$ to $3$ covers the smallest transfer. If $n=r_k(x)+1$ and $j=r_{k+1}(2x)+1$, we get

$$
2+(n-2)\varphi\ \le j < 3+(n-2)\varphi.
$$

This is exactly the ceiling formula, including the different OEIS offsets.

For odd $k\ge9$, $55-34\varphi=\psi^9\le\psi^k<0$. Put $n=F_k+2$. Since $F_k\varphi=F_{k+1}-\psi^k$, the true position is $F_{k+1}+3$. Meanwhile $2<2\varphi-1/4-\psi^k<3$, using $1.61803<\varphi<1.61804$. The proposed position is $F_{k+1}+2$, proving the infinite family.

## Reproduction and scope

```sh
lake exe cache get
sh reproduce.sh
python3 check_hanoi.py
```

[A391394.lean](A391394.lean) starts with the recursive transfer traces. `HanoiRanks.topZeros_eq` verifies the Hilbert interpretation. `rank_formula`, `arbitrarily_large`, `counterexample` and `disproof` give the claims above. The script prints axiom use and replays the module with `leanchecker`.

[check_hanoi.py](check_hanoi.py) independently plays 1,048,575 legal moves using the lowest set bit of the move number, computes a Hilbert index directly, and checks all 610 terms of [Karttunen’s table](https://oeis.org/A165404/b165404.txt) by digest. It compares 10,946 ranks using integer square roots. The first of 152 mismatches with the proposal is 36. Firstness is a finite check. The infinite disproof and the witness at 36 are formal.

The [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A391/A391394.seq) gives the conjecture. Clark Kimberling supplied A184732. The peg interpretations and classical transfer are prior work. Searches by identifiers, rank formula and numerical witness on 28 December 2026 found no earlier resolution. Independent review pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
