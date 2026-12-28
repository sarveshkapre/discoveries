# Why twice the interior count leaves three points

For $n\ge 1$, draw every infinite line determined by two vertices of a row of $n$ congruent rectangles. Let $B$ count the distinct finite intersections of those lines, and $A$ the distinct crossings in the regular two-row drawing of $K_{n+1,n+1}$. Then

$$B = 2A+3.$$

This proves the July 3, 2025 observation of Andrei Zabolotskii in [A347750](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A347/A347750.seq), the 2021 entry by Scott R. Shannon and N. J. A. Sloane. The interior sequence is Stéphane Legendre’s [A159065](https://oeis.org/A159065) evaluated at **$n+1$**. The formula excludes $n=0$, where only one line exists. At $n=1$ there are four vertices and a single central crossing.

## A reflection with a missing line

Use an affine change of units so the rows are at heights $t=0,1$ with horizontal coordinates $0,\ldots,n$. Such a change preserves incidences, the inside of the strip, and parallelism. Use coordinates $(t,x)$ to match the Lean file. Besides the two horizontal lines there is one transversal for each ordered pair of indices,

$$x=(1-t)i+tj.$$

In the open strip these transversals are precisely the drawn edges. A point on a vertical side is on just one transversal there, since a strict convex combination can equal an extreme coordinate only with both endpoints there. Intersections on the two rows give exactly $2(n+1)$ vertices.

Keep the bottom indices fixed and send $j$ to $n-j$ on the top. The following formula does this simultaneously on **points**, which is essential for multiple crossings.

$$F(t,x)=\left(\frac{t}{2t-1},\frac{nt-x}{2t-1}\right).$$

Substituting the transversal equation gives the one with indices $(i,n-j)$. Distinct lines remain distinct. For the new height $t'$, we have $2t'-1=1/(2t-1)$, and substitution gives $F^2=\mathrm{id}$. Negative heights move to $(0,1/2)$ and heights above one to $(1/2,1)$. Thus exterior intersections correspond bijectively to interior ones away from $t=1/2$.

At the missing height the horizontal coordinate is $(i+j)/2$. The extreme sums $0,2n$ each have only one representation. Every intermediate sum $s$ has two distinct representations. Take $i=\min(n,s)$, $j=s-i$ and also use $(i-1,j+1)$. There are exactly $2n-1$ such crossings. Hence

$$B=2(n+1)+A+\big(A-(2n-1)\big)=2A+3.$$

## Scope and comparison

* [Andrei Z.’s July 2025 question](https://math.stackexchange.com/questions/5085248) suggests a projective approach. The formula here implements it without adding any point at infinity.
* [Legendre](https://cs.uwaterloo.ca/journals/JIS/VOL12/Legendre/legendre2.html) and [Blomberg, Shannon and Sloane](https://arxiv.org/abs/2009.07918) study regular or interior crossings. [A306302](https://oeis.org/A306302) describes another projective map for the interior partition.
* A related dual count is [A018808](https://oeis.org/A018808). A double point corresponds to a grid line in the $(i,j)$ plane with equation $(1-t)i+tj=x$. Grid lines of slope one cannot be written in this form. That connection gives context for the exception at infinity. The proof above uses no grid enumeration formula.

A December 28, 2026 search of the sequence pair, related grid and exterior counts, the question and its answers, public proof repositories and bibliographic indexes found no prior solution of this specific equality. Priority remains subject to review. Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.

## Verification

From this directory with the pinned Lean toolchain and Python 3.9 or later, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_intersections.py
```

[The Lean file](A347750.lean) starts from the normalized real equations. `RowCrossings.pairing` proves the bijection, `middle_count` counts its exceptions, and `formula` proves the result for all positive $n$, including finiteness and the disjoint partitions used in the count. The normalization of physical units is explained above. Kernel replay passed with only the standard axioms.

The independent check forms all vertex pairs, deduplicates homogeneous lines, then intersects line pairs with integer cross products and reduces finite points to primitive coordinates. The three columns are $n,B,A$. They matched A347750 through $n=42$ and the first 43 rows of the [A159065 table](https://oeis.org/A159065/b159065.txt). This check does not use the bijection.
