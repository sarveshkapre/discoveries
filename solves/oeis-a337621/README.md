# Empty runs in the even Conant lattice

Let $a(n)$ be the longest consecutive run of points on $x+y=n$ lying on no edge, with value zero for an empty set. Rémy Sigrist [observed in 2020](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A337/A337621.seq) that

$$|a(2n)-2a(n)|\le 1.$$

Here is a proof for every $n\ge0$. Both signs occur. Diagonals 4 and 8 have lengths 0 and 1, while diagonals 8 and 16 both have length 1.

## From three points to a whole diagonal

Write $E(x,y)$ if neither the upward nor the rightward segment from $(x,y)$ is present. This is the zero entry in [A337265](https://oeis.org/A337265) and the test in [Sigrist’s program](https://oeis.org/A337621/a337621.txt). An incoming line can stop only against a continuing line, so this also detects points on no edge.

Even points satisfy $E(2x,2y)\iff E(x,y)$ by magnification. The key extra fact is

$$E(x+1,y)\ \land\ E(x,y+1)\quad\Longrightarrow\quad E(2x+1,2y+1).$$

Thus a run of $L>0$ blanks gives $L$ doubled points and all $L-1$ intervening midpoints, a run of length $2L-1$. Conversely a run of length $M$ on diagonal $2n$ contains at least $\lfloor M/2\rfloor$ consecutive even positions in the even subsequence. Halving their coordinates gives a run on diagonal $n$. This proves the bound, including $a(n)=0$.

## A finite proof of the midpoint implication

Use the even-generation weaving equations (1), (3), (5), (6) in [McIlroy, *Reasoning about the Conant Gasket*, Dartmouth TR2023-1003](https://oeis.org/A328078/a328078_6.pdf). Begin with both segments at the origin. Magnify, weave the odd verticals, then the odd horizontals. Each encounter toggles the new line. In the [Lean file](A337621.lean) `Lattice` records these rules, with separate initial conditions on the axes. The two directions are uniquely determined by induction on $x+y$, calculating the vertical first at each point (`agree`).

Write $s(x,y)$ for the state obtained by reading the two binary expansions in parallel from the high end, padding with zeros. From state $a$, child $a_t$ appends bits $i,j$ where $t=i+2j$. The output consists of the two edge indicators.

Keep the triple $(a,e,n)$ of states at $(x,y),(x+1,y),(x,y+1)$, plus flags for $x=0$ and $y=0$. The child triples are

| Bits $(i,j)$ | Triple |
|---|---|
| $(0,0)$ | $(a_0,a_1,a_2)$ |
| $(1,0)$ | $(a_1,e_0,a_3)$ |
| $(0,1)$ | $(a_2,a_3,n_0)$ |
| $(1,1)$ | $(a_3,e_2,n_1)$ |

An axis flag survives precisely when its appended bit is zero. Starting at the origin gives 504 triples, or 517 configurations with flags. The kernel checks each configuration against the weaving equations, verifies its four child links, and checks that blank outputs at $e,n$ force a blank output at $a_3$. The origin is included, so induction covers every lattice point. The uniqueness proof identifies the table with the given lattice. In particular, the finite calculation has no cutoff in the size of the diagonal.

## Rebuilding the certificate

For the derivation, let $V,H$ be the two bivariate indicator series over $\mathbb F_2$. Magnification duplicates each segment. Toggling takes a prefix sum in characteristic two. Splitting into even and odd coordinates gives

$$V=(1+Y)V^2+\frac{X}{1+Y}H^2,$$

$$H=(1+X)H^2+\frac{Y}{1+X}V^2+\frac{XY}{(1+X)(1+Y)^2}H^2.$$

For example the odd verticals use the horizontal prefix in $Y^2$ repeated on two successive rows, giving $(1+Y)/(1+Y^2)=1/(1+Y)$. The odd horizontals use the vertical prefix in $X$ on the odd rows.

The [generator](check_conant.py) expands these formulas, selecting one parity of each exponent and halving after subtracting those bits. It first makes both denominator exponents even. The remaining rational factors are then squares and come through the section operator with exponents halved. This closes on 12 series and gives 81 reachable vectors of coefficients. The generator packs outputs, steps, configurations and child indices into fixed-width fields. The series explain how to find the tables. **The proof checks the tables from the weaving equations directly**, so neither the generator nor the series calculation is a trusted assumption.

```sh
lake exe cache get
sh reproduce.sh
python3 check_conant.py
```

The replay prints the six target axiom sets and runs `leanchecker`. The Python script (3.10+) reproduces all table constants byte for byte, independently propagates edges by Sigrist’s line priorities, compares both indicators through diagonal 511, and tests all doubling pairs through $n=4095$. Supplying [the OEIS table](https://oeis.org/A337621/b337621.txt) as a local filename additionally checks all 8,192 values.

## Prior work and scope

McIlroy (2023) gives the weaving recurrences. [JamesSlash’s Lean proof of A328078](https://github.com/lefttosolve2/open-math-agents/blob/dbbfe278e059ef4820647c7842102bc862661587/proofs/oeis-a328078.lean) already computes the two indicators with an 81-state binary automaton to count regions and prove the transposition property. This submission derives its own table and claims no priority for the automaton. It uses **joint** neighbor configurations for the midpoint lemma and longest-run bound. Searches on 28 December 2026 by sequence, author, antidiagonal runs and related Conant proofs found no prior proof of that bound. Independent review and historical priority remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization, generator and checks.
