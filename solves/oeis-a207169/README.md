# Two words count a binary grid with the center-zero rule

R. H. Hardin’s [A207169](https://oeis.org/A207169) (15 February 2012,
[source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A207/A207169.seq)) counts binary
rectangles avoiding 000 and 101 left to right and 001 and 101 top to
bottom. Fix height $h\ge1$, put $q=h-1$ and let $T_k$ count width $k$.

**Theorem.** For every $k\ge12$,

$$
\begin{aligned}
T_k={}&T_{k-1}+(4q+1)T_{k-3}+q(T_{k-4}+T_{k-5})\\
     &-q^2(3T_{k-6}+2T_{k-7})+q^3 T_{k-9}.
\end{aligned}
$$

This proves the proposed recurrence at every height in the entry.
The two small-height recurrences also hold from their stated starting
indices. All seven empirical column polynomials follow from the same
bijection.

## Encoding a column

The top bit is free. In the other $q$ positions, a zero forces zeros all
the way to the bottom, because a 01 below the top would complete a
forbidden vertical triple. Encode those positions by a blank if they are
all ones, otherwise by the row of the first zero, one of $q$ marks.

Horizontally, every internal zero must have different neighbors. If its
column carries a mark $j$, the bottom row forces exactly one of the
neighboring columns to carry a mark. The test at row $j$ then forces
that mark to have index at most $j$. Conversely these conditions
guarantee different neighbors at every zero of that column.
A blank center imposes no test. Apply this description separately to the
top row with one possible mark and to the lower rows with $q$ possible
marks. Thus

$$
T_k=F_1(k) F_q(k),
$$

where $F_s(k)$ counts words of length $k$ on a blank and $s$ marks,
with the test imposed at the interior positions.

## Endpoints and the shorter recurrence

Let $G_s(k)$ count the same words after prepending a fixed blank, so
the first letter is now tested when it has a right neighbor. Put
$B=s(s+1)/2$. For $k=0,1,2$ the padded counts are $1,s+1,s+1+B$.
For length two a marked first letter requires an ordered pair of marks,
the second at most the first.

With at least three letters left, an initial blank removes one position.
An initial mark forces another mark, then a blank. The two marks are
equal, since each is at most the other. Hence

$$
G_s(k+3)=G_s(k+2)+sG_s(k).
$$

In an unpadded word of length $k+3$, split according to the first
blank. It occurs in the first three places. The prefix through that blank
is either a blank, a mark followed by a blank, or two weakly increasing
marks followed by a blank. Therefore

$$
F_s(k+3)=G_s(k+2)+sG_s(k+1)+BG_s(k).
$$

For lengths below three all letters are free. In particular
$F_s(k+6)=F_s(k+5)+sF_s(k+3)$ for $k\ge0$.

## The product identity

Fix $j\ge3$. Start with three symbols $a,b,c$ for $F_1$ at $j,j+1,j+2$
and three more for $F_q$. Extend either triple by repeatedly taking the
last entry plus $s$ times the first, with $s=1,q$ respectively, then
dropping the first entry. Substituting the resulting products through
$j+9$ and collecting terms gives the displayed identity with $k=j+9$.
`CenteredGrid.row` checks this polynomial identity in Lean. For $s=1$
the shorter recurrence starts one step earlier by the initial data.
At height one the other factor is constant. At height two the product
is a square, giving the order-six identity in `second_row`.

## Verification and prior results

```sh
lake exe cache get
sh reproduce.sh
python3 check_grid.py
```

`CenteredGrid.total n k` is the cardinality of the subtype of actual
admissible grids with $n+1$ rows and $k$ columns. `product_formula`,
`row`, `first_row`, `second_row` and `columns` prove the conclusions
from this definition. The Python check compares with an independent
column-pair transfer using the four literal forbidden strings at 360
sizes. Pass a local copy of [Hardin’s table](https://oeis.org/A207169/b207169.txt)
to check all 1,512 published terms as well.

* [Adrian Perez Fontelles and Gaspard Moulinier](https://github.com/twentyseventhllc-lgtm/OEIS-Settled/blob/003d9c72abaf04c046fc7a4fb22c37a2aae22cb9/paper-sources/A207/A207169.tex) proved the formulas for widths 1 through 5 in September 2026. The recurrence here treats arbitrary positive heights.
* [Blake Stone’s width-six proof](https://github.com/blakestone-x/math/blob/545acdfe17dffc76d685d710a7164acc29761efc/MonotoneGrids/README.md) includes A207167.
  The [width-seven transfer study](https://github.com/isitsolved/journal/blob/1afb51aa73977495b14c83436f3f46fd3a56c3e3/papers/iis-2611-00300-width-7-arrays-round-11-68-recurrences-2-closed-forms-and-21/README.md) covers A207168,
  also discussed in [Left to Solve #293570](https://github.com/lefttosolve2/open-math-agents/issues/293570).
  These fixed columns receive no separate claim.
* Our [A207453 proof](https://github.com/sarveshkapre/discoveries/pull/207)
  supplies the vertical encoding and its Lean lemmas. That grid forbids
  000 and 001 horizontally. Here 000 and 101 lead to a different word
  class, endpoint count and recurrence.
* Searches on 28 December 2026 by identifier, forbidden pairs, neighboring
  records and recurrence found no earlier all-height proof of this row
  identity. Historical priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
proof, formalization and checks.
