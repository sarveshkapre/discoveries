# Sliding medians on any finite alphabet

R. H. Hardin's [A250140](https://oeis.org/A250140) of 13 November 2014 counts length $n+2$ words over $0,\ldots,k$ whose consecutive triples have nondecreasing medians. The [source](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A250/A250140.seq) asks about recurrence order down the columns and polynomial degree along the rows. The table starts at $n=k=1$. Here $n=0$ also works.

**Column theorem.** Write $X$ for the forward shift in $n$. For $k\ge1$ the following monic polynomial annihilates the column from the start.

$$
\chi_k(X)=(X^3-X^2-k)^2\prod_{l=1}^{k-1} B_{l,k-l}(X),
$$

$$
B_{l,r}(X)=X^7-X^6-(2p+l+r)X^4-pX^3-pX^2+p^2X+p^2,\qquad p=lr.
$$

Its degree is $7k-1$ and its constant is $k^2((k-1)!)^4$. This gives a recurrence of the proposed order. Minimality is a separate question. At $k=1$ the square expands to $X^6-2X^5+X^4-2X^3+2X^2+1$, as in Hardin's formula.

**Row theorem.** For fixed $n$, the count is a polynomial of degree exactly $n+2$ in $k$.

## Why seven states suffice inside the alphabet

Let $W_m(a,b)$ be the sequence counting continuations of $a,b$ by $n$ more letters, requiring the next median to be at least $m$. For zero more letters the count is one. A letter below $m$ may be replaced by any other such letter. Indeed a legal triple has at most one low letter and its median is independent of that letter. The next lower bound only increases, so induction on the remaining length proves the claim.

At level $m$ set $l=m$, $r=k-m$. Write $L$ for a fixed low letter, $E$ for $m$ and $H$ for a sum over the $r$ higher letters. Thus $LH$ denotes $\sum_{i>m}W_m(0,i)$, without a factor $l$. To handle jumps past $m$ use two auxiliary sums, with both indices from $m$ to $k$.

$$
U_m=\sum_{i,j}W_{\min(i,j)}(i,j),\qquad
V_m=\sum_{i,j}W_{\min(i,j)}(0,j).
$$

The desired count is $U_0$ because the first median is always at least the minimum of the first two letters. Splitting off pairs with minimum $m$ gives

$$
U_m=EE+EH+HE+U_{m+1},\qquad
V_m=(r+1)LE+LH+V_{m+1}.
$$

Write $U,V$ for the sums at $m+1$. Appending one letter gives the following equations at an interior level.

| Current suffix | After applying $X$ |
|---|---|
| $LE$ | $EE+EH$ |
| $LH$ | $HE+U$ |
| $EL$ | $LE+LH$ |
| $EE$ | $l\,EL+EE+EH$ |
| $EH$ | $l\,HL+HE+U$ |
| $HL$ | $r\,LE+V$ |
| $HE$ | $r(l\,EL+EE)+V$ |

For example, from $HE$ the high letter $i$ gives $r$ choices. Appending a low or equal letter gives median $m$. Appending a high $j$ gives median $\min(i,j)>m$ with retained suffix $(m,j)$. The old $m$ is now low, giving $V$. From $EH$ the two high letters are both retained on a jump, giving $U$ instead.

Suppose $P(X)$ kills $U,V$. Apply it to all seven equations. Since $P$ commutes with $X$, the resulting equations are homogeneous. For a check on the elimination, write $M$ for the seven-by-seven matrix of the right column with $U=V=0$. Expansion gives $\det(XI-M)=B_{l,r}(X)$. Equivalently, substitute the seven equations repeatedly in $B_{l,r}(X)$ applied to each component needed by $U_m,V_m$. This is the calculation in `seven`. Hence $B_{l,r}P$ kills both sums at level $m$.

At $m=k$ only $LE,EL,EE$ are needed. Their shifts are $EE,LE,k\,EL+EE$. At $m=0$, after killing the higher sums, only $EE,EH,HE$ are needed. Their shifts are $EE+EH,HE,k\,EE$. Each triple gives $X^3-X^2-k$. Descending from the top proves the product formula, including the empty interior for $k=1$.

## Rows by relabeling

A word using exactly $d$ distinct letters has a unique increasing relabeling onto $0,\ldots,d-1$. Relabeling preserves every median comparison in both directions. If $P(n,d)$ counts such surjective words satisfying the condition, then

$$
T(n,k)=\sum_{d=0}^{n+2}P(n,d)\binom{k+1}{d}.
$$

The increasing permutation witnesses $P(n,n+2)>0$. The last term has positive leading coefficient $P(n,n+2)/(n+2)!$ and all others have smaller degree.

## Earlier work and scope

Adrian Perez Fontelles used a fixed transfer matrix and finite checks for individual columns, including [A250134](https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/09501-10000/09914-PROOF.pdf) and [A250139](https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/06501-07000/06947-PROOF.pdf), both dated 8 September 2026. The latter uses 512 vertices for $k=7$. The individual cases belong to that prior work. This submission gives the factors symbolically for arbitrary $k$. Searches on 28 December 2026 for A250140, the adjacent columns, nondecreasing sliding medians and Hardin's order found no earlier general proof. Priority and independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the proof, formalization and checks.

## Reproduction

Run in this directory with the pinned Lean toolchain, Lake and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_words.py
```

[The Lean file](A250140.lean) defines the literal words in `MedianWalk.valid` and `wordCount`. Theorems `total_eq` and `hardin` prove the column theorem. Theorems `row` and `top_pos` give the row expansion and strict positivity of its top coefficient. [Check.lean](Check.lean) prints the axiom sets before kernel replay.

[check_words.py](check_words.py) implements an independent left-to-right count with exact letters and compares 1,080 cases to the seven-state computation. It checks nine recurrence polynomials and the first three displayed rows at six arguments, enough by their degree bounds. It also regenerates all 9,999 published entries in antidiagonal order and compares their SHA-256 with the [Hardin table](https://oeis.org/A250140/b250140.txt). For a direct comparison run `python3 check_words.py /path/to/b250140.txt`. None of the word-counting theorems assumes those data.
