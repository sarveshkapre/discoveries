# Eulerian paths through a width-five strip

[OEIS A252863](https://oeis.org/A252863), submitted by Muhammad Kholilurrohman on December 23, 2014, counts Eulerian trails in the square lattice induced by

$$1\le x+y\le 2n,\qquad -2\le x-y\le2.$$

Fix the start at $(n-1,n+1)$ and the finish at $(n+1,n-1)$. This counts each trail once up to reversal. We prove [Robert Israel's empirical rule of December 26, 2014](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A252/A252863.seq) for every $n\ge1$.

$$a_1=1,\quad a_2=16,\quad a_{n+2}=20a_{n+1}-16a_n.$$

Multiplying the recurrence by $z^{n+2}$ and summing gives $\sum_{n\ge1}a_nz^n=(z-4z^2)/(1-20z+16z^2)$. In particular $a_n=4^{n-1}$ times entry $n$ of [A004253](https://oeis.org/A004253).

## Why connectivity is the only obstruction

At each vertex of degree four, pair its four incidences according to the two passages of a trail. There are three choices. A degree-two vertex has a forced pairing. Conversely these pairings split the edges into a single open trail between the two leaves and possibly some closed circuits. Indeed, regard each edge as a node and link nodes for paired incidences. Every node has degree two except the two at the leaves, of degree one. Starting at the designated leaf fixes the order and direction uniquely if there are no circuit components.

Equivalently, color edges with two colors, requiring equality on each paired passage and color zero at both leaves. A nonzero coloring exists exactly when there is a detached circuit. This criterion lets the proof check connectivity locally without enumerating paths.

## One block

Write $u=x+y$ and $v=x-y$. They have the same parity, and $x=(u+v)/2$, $y=(u-v)/2$. Edges change each new coordinate by one in absolute value. Odd slices have two vertices at $v=\pm1$, even slices have three at $-2,0,2$.

Cut immediately after an odd slice. In increasing order the four edges run from the lower vertex to $-2,0$, then from the upper vertex to $0,2$. The first slice pairs the edges as $12|34$. At each nonfinal even slice the two outer vertices continue their edges. The center pairs the two middle inputs and two middle outputs in one of three ways. The next odd slice supplies two further independent pairings, one on the lower pair of ports, one on the upper pair. There are $n-1$ such blocks. At the last even slice the outer edges end at the leaves and the middle two join.

For clarity, `blockPaint` in [A252863.lean](A252863.lean) writes out exactly these constraints. The inputs are $e,f,g,h$, the center outputs $j,k$ in increasing order, and the next cut is $a,b,c,d$. Thus the three local tests use $(g,f,k,j)$, $(e,j,a,b)$ and $(k,h,c,d)$, with the first test read from top to bottom. A separate bit records whether any edge has color one, including previously processed edges.

## The count

For a cut without a closed component the four ends are paired in one of three ways. The attainable boundary colors are exactly those constant on each of the two pairs. If a component closes, a nonzero internal coloring with zero boundary persists forever.

At a single vertex acting on two ports, continuing preserves the pairing and crossing transposes those ports. Joining the inputs to each other closes a circuit if already paired. Otherwise their partners join, and the two new ports pair up. Applying this rule three times gives the following counts among the 27 choices.

| Incoming | $12\mid34$ | $13\mid24$ | $14\mid23$ | Circuit |
| --- | ---: | ---: | ---: | ---: |
| $12\mid34$ | 12 | 4 | 4 | 7 |
| $13\mid24$ | 12 | 4 | 4 | 7 |
| $14\mid23$ | 8 | 4 | 4 | 11 |

The final join of 2 and 3 accepts the first two states and rejects the third. Let $P_r$ count completions with $r$ blocks left from either of the first two states, and $Q_r$ from the third. The first two counts agree by their equal rows and end conditions. Thus

$$\binom{P_{r+1}}{Q_{r+1}}=\begin{pmatrix}16&4\\12&4\end{pmatrix}\binom{P_r}{Q_r},
\qquad (P_0,Q_0)=(1,0).$$

The matrix has trace 20 and determinant 16. Elimination proves the recurrence since $a_n=P_{n-1}$.

## Verification and attribution

`Congo.slices` and `Congo.edges` check the coordinate facts. `Congo.paths` counts the connected transition systems by the edge-color test. The correspondence with ordered Eulerian trails is the elementary argument above. Lean derives the full transfer table from the local constraints and checks `Congo.initial`, `Congo.recurrence` and `Congo.factor`. Its index is $n-1$. Run in this directory with the pinned dependencies.

```sh
lake exe cache get
sh reproduce.sh
python3 check_paths.py
```

Lean 4.33.1 kernel replay passed with only the standard axioms. The independent Python test starts from Cartesian lattice edges and enumerates trails by unused-edge sets for $1\le n\le6$. Pass a local copy of [Kholilurrohman's table](https://oeis.org/A252863/b252863.txt) as an argument to compare all 300 values. Both comparisons passed.

Pierre Audibert, *Mathematics for Informatics and Computer Science*, `36.5.1, Table 36.2, gives a search through $n=7$ for $P(2n,5)$. [Kholilurrohman and Minato](https://www-alg.ist.hokudai.ac.jp/~thomas/TCSTR/tcstr_14_77/tcstr_14_77.pdf) give an algorithm for Eulerian path enumeration. [Sequencelib](https://github.com/provables/sequencelib/blob/dfb06c18bba196b5aa5bcb3725fe9d201fb9a61a/Sequencelib/Synthetic/A252/A252863.lean) records a synthesized formula using the factor of four and the companion recurrence. We credit the formula and numerical data to prior work. The contribution here is the proof from the graph. Searches on December 28, 2026 by both sequence IDs, initial terms, graph name and authors found no previous derivation for this strip. Independent review pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.
