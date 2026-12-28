# Why the first symmetrized strip map has periods divisible by four

**Result.** If $F$ is the permutation in [A368121](https://oeis.org/A368121), $p$ is a nonzero lattice point and $F^n p=p$, then $4\mid n$. This proves Hugo Pfoertner’s divisibility observation in [A368124, January 2024](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A368/A368124.seq). The origin accounts for the initial 1.

A tempting argument counts one octant per step. It fails even for the orbit of $(2,0)$, which has length 12. The proof instead follows the displacement **after undoing two ideal steps**.

## The period argument

Let $L$ rotate counterclockwise by $45^\circ$, $R=L^2$, $B=R^{-1}$, $J(x,y)=(x,-y)$ and $V(x,y)=(-x,y)$. Set $G=BF^2$. We need four facts about the integer map.

1. $\|Fp-Lp\|<1$.
2. $F$ commutes with $B$.
3. $FJF=J$.
4. If $Fp=Vp$, then $Gp=p$.

[The matching proof](Matching.md) verifies all four for the specified rule, including the finite local calculation. The following deduction from them is formalized in [Lean](A368124.lean).

Suppose $4\nmid n$. Choose $t=1$ or $2$ with $nt\equiv2\pmod4$. For every nonzero point of period dividing $n$,

$$G^{nt}p=B^{nt}F^{2nt}p=-p.$$

The same period condition holds along the $G$-orbit by commutation. All points there remain nonzero because $F$ is injective by (3) and fixes zero by (1). Also $\|Gp-p\|<2$ by (1). Thus the integer height changes by at most one in each step, and on the way to $-p$ we encounter a nonzero horizontal point $q$.

Write $S(x,y)=(y,x)$ and $A=-S$. Call $x$ a point with a diagonal return if $F^m x=Sx$ or $Ax$ for some $m\ge0$.

* The horizontal point $q$ cannot have such a return. On the horizontal axis $Sq=Rq$ and $Aq=Bq$. Either equality, iterated $n$ times by commutation, would make a quarter-turn to power $n$ fix $q$.
* A diagonal return at $Fx$ implies one at $x$, with two more steps, since $FSF=S$ and $FAF=A$ by (2) and (3). Undoing a quarter-turn merely interchanges the two diagonal reflections. Consequently no $G^k q$ has a diagonal return.

Put $c=1/\sqrt2$ and define two signed linear forms

$$a(x,y)=(1+c)y-cx,\qquad b(x,y)=cy-(1+c)x.$$

For $x$ on the $G$-orbit of $q$ consider $y=Fx$, $z=Fy$. Expanding the squares gives

$$(1+c)(\|y-Lx\|^2-\|y-Sx\|^2)=-2a(x)b(y),$$
$$(1+c)(\|z-Ly\|^2-\|z-Vy\|^2)=-2b(y)a(Gx).$$

If the first product $a(x)b(y)$ were nonpositive, we would have $\|y-Sx\|<1$, forcing $y=Sx$ by integrality. This is a diagonal return. If the second product were nonpositive, $z=Vy$ would similarly force $Gy=y$ by (4), impossible because $G^{nt}y=-y$. Thus $a(x)$ and $a(Gx)$ are nonzero and have the same sign. This contradicts $G^{nt}q=-q$.

## Verification

Use the pinned Lean toolchain and Python 3.9 or newer. Run in this directory with Python assertions enabled.

```sh
lake exe cache get
sh reproduce.sh
python3 check_local.py
python3 check_orbits.py
```

* `StripCycles.four_dvd_period` proves the full period criterion from `Rules`, including both reflection tests and the discrete axis crossing. Kernel replay passed with only the standard axioms.
* [Matching.md](Matching.md) and [check_local.py](check_local.py) discharge the hypotheses outside Lean. The exhaustive check uses rational arithmetic in $\mathbb Q(\sqrt2)$ on 79 phase boxes, 19 boundary intervals and the small neighborhoods. This is the computer-assisted portion of the proof.
* [check_orbits.py](check_orbits.py) is a separate regression test. It uses integer square roots to implement the map directly. It checks 10,001 inputs and twelve cycle lengths at the [published starting points](https://www.randomwalk.de/sequences/a368125_start.txt). For the table comparison, download [Pfoertner’s file](https://oeis.org/A368121/b368121.txt) and run `python3 check_orbits.py b368121.txt`. All 10,001 outputs agreed. These finite orbits are independent of the universal argument.

## Limits and attribution

The result covers finite periods. It does not assert that all trajectories return or settle the description of eight islands. The second sector convention [A368126](https://oeis.org/A368126) has different local behavior. For example, its map sends $(15,-6)$ to $(15,6)$ and then $(7,15)$, so the horizontal counterpart of rule (4) fails. No claim is made for [A368129](https://oeis.org/A368129).

Klaus Nagel introduced the [strip bijection](https://oeis.org/A307110) and the mirror construction. Rainer Rosenthal and Hugo Pfoertner described the [local distance minimization](https://oeis.org/A367150). Pfoertner supplied the original programs, conjecture and numerical data. Searches on December 28, 2026 for the two symmetrizations and cycle sequences, the named authors, strip maps and period divisibility in English and German, public proof repositories and bibliographic records found no prior proof for A368124. Independent review remains pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and verification programs.
