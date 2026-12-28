# Counting six-letter words with no additive square

R. H. Hardin’s [A215193](https://oeis.org/A215193) asks how the number of admissible **words of length six** varies with the alphabet $\{0,\ldots,n\}$. Two consecutive blocks of the same positive length may never have the same sum. For example, $010201$ is one of the 30 words for $n=2$. The word $012012$ passes all the singleton and pair tests but fails the triple test.

**Result.** Hardin’s empirical recurrence holds at every index $m\ge17$. In fact its order 16 is minimal, even if a recurrence need only hold eventually. [`AdditiveSquares.recurrence`](A215193.lean) proves the source conjecture in Lean. Minimality is a separate exact calculation below.

Write $a_m$ for the count. In lag order $1,\ldots,16$ the coefficients of $a_m=\sum_{j=1}^{16}c_j a_{m-j}$ are

$$
(2,1,-2,-2,-2,5,2,0,-2,-5,2,2,2,-1,-2,1).
$$

The zero at lag eight matters. A shorter description uses $\Delta_d a_n=a_{n+d}-a_n$.

$$
\Delta_1^2 \Delta_2^2 \Delta_3^2 \Delta_4 a_n=0 \qquad(n\ge1).
$$

The forward differences commute, and expanding gives exactly the displayed coefficients with $m=n+16$.

## Why a difference counts boundary points

There are five possible pairs of adjacent singletons, three pairs of adjacent two-letter blocks and one pair of triples. Each forbidden equality is linear. It suffices to annihilate the count satisfying **any chosen subset** of the nine equalities. Indeed, forbidding one more equality subtracts the count with that equality imposed. Repeat nine times. This is inclusion–exclusion in [`count_of_plans`](WordBox.lean).

For an intersection, use twelve nonnegative coordinates $x_i$ and $n-x_i$ for $0\le i<6$. Each pair sums to the same height, initially $n$. A face adds requirements that some coordinates vanish. Choose an integral nonnegative direction $u$ on the face, satisfying all the equalities, with height $d$ among the unused steps.

Adding $u$ injects level $n$ into level $n+d$. As a simple example, the direction adding one to every letter preserves all nine equalities. On the full box the difference with step one counts exactly the words at the new level with at least one zero. Assigning a word to its first zero makes this decomposition disjoint.

For the general step, points have labels and a vector $y$ of remaining slacks. Initially the label and slacks agree. After a projection, slacks can be rational, can have height larger than the level, and some must be strictly positive. We maintain three facts.

1. A label at level $n$ has slacks of height at least $n$ satisfying the current equations and inequalities.
2. Translation by any admissible integral direction raises the level by its height and adds that direction to the slacks.
3. Translation back from the raised level is possible whenever the resulting slacks meet the inequalities.

The initial box has these properties. In particular, subtracting $u$ gives an exact membership test for the translated copy. Take any remaining label at level $n+d$ and form

$$
 t=\min_{u_j>0} y_j/u_j,\qquad z=y-tu.
$$

Choose the first minimizing coordinate $i$, with strict coordinates ordered before weak ones and ties within a class broken by index. Failure to subtract $u$ means $0\le t<1$ at a weak pivot and $0<t\le1$ at a strict one. This includes a tie at $t=1$ precisely when a strict inequality blocks the subtraction.

The new slacks $z$ have $z_i=0$ and height at least $n+d-td\ge n$. For coordinates with $u_j=0$ keep the old inequality. Among coordinates where $u_j>0$, require $z_j>0$ exactly for those earlier than $i$ in the order. These conditions and the interval for $t$ characterize the piece. To see why the previous strict inequalities survive, if $t>0$ then $z_j+tu_j>0$ wherever $u_j>0$. If $t=0$ the pivot is weak, so every formerly strict moving coordinate precedes it.

Keep the original label, even when two projections agree. A further direction $v$ on this face has $v_i=0$. Thus adding or subtracting $v$ leaves $t$ fixed and changes $z$ by exactly the same vector. In the backward direction, the preceding reconstruction first restores the old inequalities, so the old backward translation applies. All three facts therefore hold for each new piece at level $n$.

It follows that $\Delta_d$ gives the sum of counts on the new faces. Induct down a tree, spending one step per split. An empty positive-height face contributes zero at all levels in question. This proves [`Plan.vanishes`](FaceSweep.lean).

## Certifying the 512 trees

A split may scale a direction of height $h$ by $d/h$ when $h$ divides an unused step $d$. It must supply a child for **every** positive coordinate of the scaled direction. A leaf needs a proof that the current face is empty at positive height.

One such proof is a letter forced to be both zero and the full height. The other is an integer combination of the chosen equalities. Suppose its coefficients on the lower coordinates are $b_i$. At height $H>0$, a lower bound on the combination divided by $H$ is the sum of the following contributions.

| Constraint on the letter | Contribution |
|---|---:|
| Fixed at zero | $0$ |
| Fixed at $H$ | $b_i$ |
| Free in $[0,H]$ | $\min(0,b_i)$ |

If this sum is positive, the combination cannot vanish. [`wall_empty` and `proveTree_sound`](FaceCertificate.lean) justify the leaf and split tests.

[`make_book.py`](make_book.py) searches for directions of heights one through four and for short separating combinations. It emits [a dictionary](FaceTables.lean) of 214 directions and 930 obstructions. The deterministic traversal visits 123,180 nodes, including 103,300 empty leaves. Bit masks speed up lookup. They carry no mathematical assumptions. Lean checks each witness, its applicability, every child and the entire range of root masks using kernel reduction. The 22 intervals limit peak memory. There is no assumption that searching for small directions always succeeds.

## Why no shorter recurrence works

For this calculation put $a_0=0$. The recurrence shows that multiplying $\sum_{n\ge0}a_n z^n$ by

$$
 D=(1-z)^2(1-z^2)^2(1-z^3)^2(1-z^4)
  =(1-z)^7(1+z)^3(1+z+z^2)^2(1+z^2)
$$

gives a polynomial $P$ of degree at most 16. We need only $a_0,\ldots,a_{16}$.

Here is an independent count. Fix the interior $b,c,d,e$ of $abcdef$ and check $b\ne c$, $c\ne d$, $d\ne e$ and $b+c\ne d+e$. The forbidden left and right endpoints, restricted to the alphabet, are $L=\{b,c+d-b\}$ and $R=\{e,c+d-e\}$. From $(n+1-|L|)(n+1-|R|)$ remove the diagonal $f=a+h$ where $h=b+c-d-e$. Its length is the number of integers in $[\max(0,-h),\min(n,n-h)]$ outside $L\cup(R-h)$. Summing gives the initial values without using a recurrence.

[`check_counts.py`](check_counts.py) implements those finite sums and obtains these coefficients for $P$, starting at degree zero.

```text
0 0 30 380 1988 5580 11394 17084 20602 19128 14516 8152 3586 972 268 0 0
```

Here $P(1)=103680$ and $P(-1)=1088$. The remainders modulo $1+z+z^2$ and $1+z^2$ are $-144-72z$ and $-32+64z$ respectively. Thus $P$ and $D$ are coprime over the rationals. Any eventual homogeneous constant-coefficient recurrence over the rationals would give a polynomial $Q$ with $QP/D$ polynomial, hence $D$ divides $Q$. Its degree must be at least 16.

## Reproduce

Run from this directory with the pinned Lean toolchain and Python 3.10 or later. The Lean run can take several minutes.

```sh
lake exe cache get
sh reproduce.sh
python3 -IB make_book.py
python3 -IB check_counts.py
```

The shell script compiles five modules, prints axioms for 12 declarations in [`Check.lean`](Check.lean) and replays each module with `leanchecker`. The Python checks use only the standard library. The generator compares the entire Lean dictionary byte for byte. The count check enumerates all words through $n=5$, counts endpoints through $n=16$, checks the numerator and verifies the digest of the 135-term sequence after extension by the recurrence. Neither Python script is a premise of the Lean theorem.

For a direct file comparison, save Hardin’s [row file](https://oeis.org/A215193/b215193.txt) and [array file](https://oeis.org/A215190/b215190.txt) as `b215193.txt` and `b215190.txt` in the same directory and run `python3 -IB check_counts.py /path/to/files`. The script checks both SHA-256 digests, all 135 terms of the row and all 12 available row-six entries in the array. The terms after 16 test agreement with the published data.

## Source and credit

R. H. Hardin recorded [A215193](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A215/A215193.seq) and the [parent array](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A215/A215190.seq) on August 5, 2012. The entry labels this recurrence empirical. [A215192](https://oeis.org/A215192) concerns length five. [Gabrić and Shallit](https://arxiv.org/abs/2611.24441) study infinite words on a fixed alphabet and [ESA 2021](https://doi.org/10.4230/LIPIcs.ESA.2021.77) studies detection in an input word. Here the word length is fixed and the alphabet varies. No claim is made about infinite words or other rows.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks. The search on December 28, 2026 found no earlier proof of this recurrence. Historical priority and independent review remain open.
