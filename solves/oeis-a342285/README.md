# Why the Goldberg layers skip powers of two

Rémy Sigrist conjectured on March 30, 2021 that for every $n>1$ the central coordination number of [A342285](https://oeis.org/A342285) is six times entry $n-1$ of [A138591](https://oeis.org/A138591). The formula holds for the sector graph of [his program](https://oeis.org/A342285/a342285.gp.txt). The first layers, starting at the center, are $1,6,6,18,30,36,42,54,\ldots$.

## Graph and indexing

N. J. A. Sloane's [March 2021 entry](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A342/A342285.seq) concerns one symmetric tiling. We take the given combinatorial model as the specification. We make no assertion about other arrangements of the tile or about recovering geometry from a picture.

The program supplies radii 0 and 1 separately. Radius 2 consists of the tips $(t,1,0)$ with $t$ odd. In sector $t$ modulo 12 use unit grid edges on $0\le y<x$. Join $(t,x,x-1)$ to both $(t+1,2x\pm1,0)$. This covers the tip case too. Reversing these edges from odd $x>1$ on the bottom row gives the two predecessors in the program. Thus breadth-first search from the six tips gives radius $m+2$ after $m$ steps, precisely `layer m` in [the Lean proof](A342285.lean).

## Distance

Put $s(x)=\lfloor\log_2(x+1)\rfloor$, $g(x)=x-s(x)$ and let $b$ be 0 when $t$ and $s(x)$ have the same parity and 1 otherwise. The distance from the six tips is

$$d(t,x,y)=g(x)+b+y.$$

A north step adds one. An east step either adds one or leaves $g$ unchanged and flips $b$. On the long seam use $s(2x+1)=1+s(x)$, so the bias is preserved and the distance increases by one. On the short seam use $s(2x-1)=1+s(x-1)$. If $s(x)=s(x-1)$ the distance decreases by one, otherwise $g(2x-1)=g(x)+x-1$ and the bias flips. Thus each edge changes the value by at most one.

The bound is attained. Descend to the bottom row. Enter an even column from the preceding column, and an odd column $2u+1>1$ along the long seam from column $u$ of the previous sector. Both entries add exactly one. The even tips are one step from odd tips. This is the induction behind `Goldberg.mem_layer`.

## Counting

Let $S_m$ count $x\ge0$ with $g(x)<m$, and $E_m$ count those with $g(2x+1)<m$. Since $g(2x+1)=g(x)+x$, their difference $B_m$ counts columns with $g(x)<m\le g(x)+x$. The artificial column zero cancels. For each $x$ there are six sectors of either bias, with at most one height per sector. Hence the layer has $6(B_{m+1}+B_m)$ vertices.

Split $S_{m+1}$ into zero, odd columns and positive even columns. Each even column starts one step after the preceding odd column. Therefore

$$S_{m+1}=1+E_{m+1}+E_m,\qquad B_{m+1}+B_m=1+S_m.$$

A138591 lists the positive integers except $2^j$ for $j>0$, retaining $1=0+1$ as in M. F. Hasler's [equivalent description](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A138/A138591.seq). Indeed, a sum of $k\ge2$ consecutive nonnegative integers starting at $a$ gives $2v=k(2a+k-1)$. The factors have opposite parity, so a power of two requires the second factor to be 1 and forces $v=1$. Conversely for a non-power choose any odd divisor $d>1$ of $v$. Taking $k$ to be the smaller of $d,2v/d$ makes the other factor at least $k+1$ and gives a positive integral start.

There are $x+1-\lfloor\log_2(x+1)\rfloor=g(x)+1$ listed integers through $x+1$. So $g(x)<m$ exactly when $x+1$ precedes the $(m+1)$-st listed integer. This proves `Goldberg.formula`, where `Nat.nth` counts from zero.

## Reproduction and priority

Run from this directory with Lean 4.33.1 and the pinned Mathlib revision.

```sh
lake exe cache get
sh reproduce.sh
python3 check_layers.py
```

Replay checks both named theorems with only `propext`, `Classical.choice` and `Quot.sound`. The separate Python search checks every distance through radius 200 (126,402 vertices). Pass a local copy of [Sigrist's table](https://oeis.org/A342285/b342285.txt) as an argument to compare all 2,501 published counts. Both checks passed.

[Gregory Morse's jOEIS implementation](https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/math/lattice/GoldbergSectorLattice.java) also enumerates the sectors. Searches on December 28, 2026 by both sequence numbers, tile, author and graph name in OEIS, GitHub, Left to Solve, publication indexes and web results located computational evidence and no earlier general proof. Independent review remains open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
