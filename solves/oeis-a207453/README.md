# Binary grids with a free top row and a free last column

R. H. Hardin’s [A207453](https://oeis.org/A207453) (17 February 2012) counts binary $h\times k$ arrays avoiding 000 and 001 horizontally from the left, and 001 and 101 vertically from the top. Write $T(h,k)$ for this number, with $h,k\ge1$.

The [source](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A207/A207453.seq) gives a positive final term in the proposed uniform recurrence for $h>2$. Its individual rows have a negative final term. **The individual rows have the correct sign.** For any $h\ge1$ and $k\ge5$, writing $T_j=T(h,j)$,

$$
T_k=T_{k-1}+(3h-2)T_{k-2}+(h-1)T_{k-3}-(h-1)^2T_{k-4}.
$$

For instance, row three begins $6,36,90,330,1008$. With a plus sign the fifth term would be $1056$. The discrepancy is $2(h-1)^2 T_{k-4}$, strictly positive at every step for $h>1$.

## From the four triples to a product

The two vertical triples forbid a 0 followed by a 1 whenever there is a bit immediately above the pair. Each column is a free top bit followed by a run of ones and a run of zeros, either run possibly empty. Below the top we can mark the first zero in $h-1$ ways or leave the column unmarked. This description includes height one.

Horizontally the forbidden triples begin with 00 and exhaust both final bits. Thus only the first $k-1$ columns need to avoid adjacent zeros. In their top row mark each zero. In their lower parts mark the columns containing a zero. Two consecutive lower marks produce adjacent zeros in the bottom row, and every horizontal violation below the top gives two such marks. The two mark sets are independent, and the final column has $2h$ choices.

Let $P_q(j)$ count ways to mark $j$ positions with no adjacent marks and $q$ colors per mark. A blank initial position removes one position. An initial mark forces the next position blank. Therefore

$$
P_q(0)=1,\quad P_q(1)=1+q,\quad P_q(j+2)=P_q(j+1)+qP_q(j).
$$

The resulting formula is

$$
T(h,k)=2h P_1(k-1)P_{h-1}(k-1).
$$

To verify the recurrence directly, write $q=h-1$. For either sequence $U=P_t$ with $t=1$ or $q$, its next three terms after $a,b$ are $b+ta$, $(1+t)b+ta$, and $(1+2t)b+t(1+t)a$. Substitution in the product gives the four coefficients $1,1+3q,q,-q^2$. At heights one and two the product simplifies to a multiple of a Fibonacci sequence or its square, giving the shorter recurrences in the entry.

For an explicit column polynomial choose $r$ nonadjacent positions by removing one required gap between successive marks. This gives $P_q(k-1)=\sum_{r=0}^{\lfloor k/2\rfloor}\binom{k-r}{r}q^r$. The coefficient check below recovers all fifteen empirical polynomials.

## Proof and checks

[Lean](A207453.lean) uses zero-based offsets, so `BinaryGrid.total n k` counts $T(n+1,k+1)$. `word_count` proves the colored path count by a bijection. `product_formula` counts the subtype of actual Boolean grids by a second bijection. `row`, `plus_overshoots`, `first_row` and `second_row` prove the uniform relation, strict failure of the printed sign, and both shorter recurrences.

```sh
lake exe cache get
sh reproduce.sh
python3 check_grid.py
```

The Lean script prints axioms and replays the module with `leanchecker`. [The Python check](check_grid.py) expands the column polynomials in integer arithmetic and tests the forbidden triples directly on 22 shapes including $3\times5$. For the optional data check, save [Hardin’s file](https://oeis.org/A207453/b207453.txt) locally and run `python3 check_grid.py b207453.txt`. All 1,573 indexed values matched in the file with SHA-256 `d90478e4ef5e170d7912397137f1f7c5d411d2e93ae0382fb9d64b7e7df2d169`.

## Earlier work

The fixed widths four through seven are [A207449](https://oeis.org/A207449), [A207450](https://oeis.org/A207450), [A207451](https://oeis.org/A207451) and [A207452](https://oeis.org/A207452). [Blake Stone](https://github.com/blakestone-x/math/blob/545acdfe17dffc76d685d710a7164acc29761efc/MonotoneGrids/README.md) already explains the decreasing row subsets and certifies particular widths. For width seven see also [Salofe’s merged proof](https://github.com/lefttosolve2/open-math-agents/pull/27964), [Quantavane](https://github.com/arhancanli/quantavane-oeis-lean/blob/5573cabb213be256f91bccd977ad554f3db77e60/entries/stage7/F1/QVOEIS/A207452.lean) and the [width-seven transfer-matrix study](https://github.com/isitsolved/journal/blob/1afb51aa73977495b14c83436f3f46fd3a56c3e3/papers/iis-2611-00300-width-7-arrays-round-11-68-recurrences-2-closed-forms-and-21/README.md).

The contribution here is the arbitrary-width product with its uniform recurrence and proof of the sign correction. Searches on 28 December 2026 by identifier, fixed-width variants, pattern pairs, and initial values found no earlier proof of that uniform result. Independent review and historical priority remain open. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the proof, formalization and checks.

The original [pull request #207](https://github.com/sarveshkapre/discoveries/pull/207) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
