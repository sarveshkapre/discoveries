# Exact recurrence order for arrays with nondecreasing adjacent sums

R. H. Hardin’s [A250443](https://oeis.org/A250443) (22 November 2014,
[source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A250/A250443.seq)) asks about
$(n+1)\times(k+1)$ arrays with entries in $\{0,1,2\}$. Along each row
and each column the sums of successive pairs must be nondecreasing.

**Theorem.** For entries $0,\ldots,q$ and $w$ columns put $d=qw\ge2$.
Let $T_r$ count the arrays with $r$ rows. Its minimal characteristic
polynomial over the rationals, even on any tail, is

$$
(X-1)^{2d+1}(X+1)^{2d-1}.
$$

Equivalently $T_r=P(r)+(-1)^r Q(r)$, with exact degrees $2d$ and
$2d-2$. At $q=2,w=k+1$ the minimum order is $8k+8$ and the degrees
are $4k+4$ and $4k+2$. Replacing $r$ by $n+1$ leaves both degrees
unchanged. The same theorem covers the related [binary](https://oeis.org/A250432)
and [four-symbol](https://oeis.org/A251974) observations.

## A chain of rows

Cancelling the common entry in $x+y\le y+z$ gives $x\le z$. Thus a
legal row satisfies $x_i\le x_{i+2}$. Order the legal rows coordinatewise.
The rank of a row is the sum of its entries. A strict increase raises
rank by at least one, and incrementing the rightmost entry below $q$
preserves legality. Consequently every row of rank $u$ starts a strict
chain with exactly $d-u$ increases and none longer.

For a row $x$, let $S_x(t)$ count weakly increasing chains of $t$ rows
lying above or equal to $x$. Separating out chains whose first row is
$x$ gives

$$
\Delta S_x(t)=S_x(t+1)-S_x(t)=\sum_{y>x} S_y(t).
$$

Iteration counts a strict initial chain followed by a weak chain.
In particular $S=S_0$ has $\Delta^d S=c$ for a positive constant $c$
and $\Delta^{d+1}S=0$. The rows in even positions and those in odd
positions are two independent weak chains. Interleaving gives

$$
T_{2t}=S(t)^2,\qquad T_{2t+1}=S(t)S(t+1).
$$

## Why the alternating degree drops by exactly two

Let $E$ shift the row count by one and $\Delta=E-1$. Two differences
give particularly simple expressions.

$$
(\Delta^2T)_{2t}=(\Delta S(t))^2,\qquad
(\Delta^2T)_{2t+1}=S(t+1)\Delta^2 S(t).
$$

For sequences of degrees $i,j$ with constant top differences $a,b$,
the top difference of their product at order $i+j$ is
$\binom{i+j}{i}ab$. This follows inductively by the product rule
$\Delta(fg)=(\Delta f)(Eg)+f\Delta g$.

Now apply $(E^2-1)^{2d-2}$ to the two displays for $\Delta^2T$,
differencing within each parity. The resulting sequence alternates
between the constants

$$
A=\binom{2d-2}{d-1}c^2,\qquad B=\binom{2d-2}{d}c^2.
$$

Since $B/A=(d-1)/d$, both $A+B$ and $A-B$ are nonzero. This is the
step that rules out a shorter recurrence.

## Minimality and exact degrees

The operator used so far is $(E-1)^{2d}(E+1)^{2d-2}$. Multiplication
by $E^2-1$ kills its output. Multiplication by just one of $E-1,E+1$
does not. These statements still hold after any shift. The monic generator
of the annihilator ideal divides the displayed characteristic polynomial.
If either multiplicity were smaller, one of those two shorter products
would annihilate the sequence. Lean proves the divisibility directly
by extracting one root at a time (`factor_power`).

Bézout’s identity splits $T$ into components killed separately by the
two coprime powers. Multiplying the second component by $(-1)^r$
converts its operator to an ordinary forward difference up to sign.
Newton interpolation then writes each component in the basis
$\binom{r}{j}$. Minimality makes the last coefficient in each expansion
nonzero. This proves the stated exact degrees and genuine period two.

## Reproduction

```sh
lake exe cache get
sh reproduce.sh
python3 check_orders.py
```

`ParityRows.hardin` specializes the general theorem to A250443.
`exact_recurrence` quantifies over all polynomials and offsets.
`quasipolynomial` proves both nonvanishing top coefficients in the
binomial basis. `Grid` uses the equivalent stride-two inequalities,
with cancellation in `overlap`. All of this is in Lean.

The independent script uses [MacMahon’s boxed plane-partition
formula](https://mathworld.wolfram.com/PlanePartition.html) on the four
row and column parity subgrids. It compares 96 sizes with a literal
row-pair transfer and tests the two residual constants for 90 pairs of
alphabet size and width. Optionally pass local copies of the
[binary](https://oeis.org/A250432/b250432.txt),
[ternary](https://oeis.org/A250443/b250443.txt) and
[quaternary](https://oeis.org/A251974/b251974.txt) tables as arguments.
All 1,526 values matched.

## Prior work and attribution

The binary decomposition appears in [Christian Krause’s proof](https://oeis.org/A202093/a202093.txt)
for the complemented avoidance problem. See also Zhuorui He’s
[A202100 formula](https://oeis.org/A202100) and Joerg Arndt’s equivalence
on A250432. Adrian Perez Fontelles gives transfer proofs at individual
widths, including [A250437](https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/08001-08500/08390-PROOF.pdf),
[A250442](https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/06001-06500/06457-PROOF.pdf) and [A251969](https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/07501-08000/07519-PROOF.pdf).
The claim here concerns arbitrary width and alphabet with minimality.
Searches on 28 December 2026 by identifiers, neighboring columns,
parity decompositions and adjacent-sum conditions found no previous
general minimality proof. Independent review and historical priority
remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
proof, formalization and checks.
