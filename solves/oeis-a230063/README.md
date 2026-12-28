# Complementary diagonal neighbours in ternary strips

R. H. Hardin’s [A230063](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A230/A230063.seq) counts $n\times3$ arrays over $\{0,1,2\}$. Every cell must have at least one neighbour in an adjacent row **and** an adjacent column whose value sums with it to 2. The edges do not wrap. The same problem occurs as [column 3 of A230068](https://oeis.org/A230068).

The empirical recurrence holds from index 4 onward.

$$
a_n=7a_{n-1}+14a_{n-2}-8a_{n-3},\qquad
(a_1,a_2,a_3)=(0,9,45).
$$

## Four continuation counts

Consider the last row of a partial grid whose earlier rows have all passed the test. Each outer cell can only look to the centres above and below. If both outer cells still need a match and differ, completion is impossible. Otherwise the outer cells are either satisfied or they force one colour for the next centre.

Let $W$ say that both outer cells are already satisfied, and $C$ that the centre is satisfied. Keep the four counts of ways to append $k$ more rows, in order $(W,C)=(1,1),(1,0),(0,1),(0,0)$. Their values depend only on these two flags, as the following choices show.

* If $W=1$, both outer cells match the same centre above and hence are equal. Of the three choices for the new centre, one matches them and two do not. If $W=0$, the forced new centre always matches an outer cell.
* For the new outer pair, one choice matches the old centre twice. Four ordered choices match exactly once. When $C=1$, two more choices repeat a single nonmatching colour. The other two nonmatching pairs have unequal colours and cannot be completed.

These choices are independent because each involves a different part of the new row. Thus $v_0=(1,0,0,0)^T$ and

$$
v_{k+1}=\begin{pmatrix}
1&2&6&12\\
1&2&4&8\\
1&0&6&0\\
1&0&4&0
\end{pmatrix}v_k.
$$

At the top the two outer cells must be equal, leaving nine choices of the first row and neither flag satisfied. Hence $a_{k+1}=9(v_k)_4$. The next three vectors are $(1,1,1,1)^T$, $(21,15,7,5)^T$ and $(153,119,63,49)^T$. They give $v_3=7v_2+14v_1-8v_0$. Applying the same linear map repeatedly proves the recurrence at every index.

## Two consequences

For the series starting at $n=1$, multiplying by the recurrence denominator gives R. J. Mathar’s 2016 generating function

$$
\sum_{n\ge1}a_n x^n=\frac{9x^2(1-2x)}{(1+2x)(1-9x+4x^2)}.
$$

Let $u$ be Vladimir Joseph Stephan Orlovsky’s [A190981](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A190/A190981.seq), so $u_0=0$, $u_1=1$ and $u_{n+2}=9u_{n+1}-4u_n$. Mathar’s December 16, 2026 formula holds for every $n\ge1$.

$$
52a_n=36(-2)^n+9(9u_{n+1}-73u_n).
$$

Both sides have the same three starting values and satisfy the same recurrence, since the characteristic polynomial factors as $(t+2)(t^2-9t+4)$.

## Reproduce

Run from this directory with elan and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 enumerate.py
```

[The Lean file](A230063.lean) counts the subtype of all functions from the row indices to triples of `Fin 3`. A row stores the centre first and then the left and right cells. `validRow` checks the actual neighbours and `valid` tests every row, using `none` at both boundaries. The count at zero is unused. The finite colour cases are evaluated in Lean with `simp +decide`. No transition counts are postulated.

The three public targets are `DiagonalPairs.initial`, `DiagonalPairs.recurrence` and `DiagonalPairs.mathar`. The generating function is a written consequence. The script compiles with Lean 4.33.1 and [pinned Mathlib](lakefile.toml), prints the axiom reports and replays the module with `leanchecker`. All three reports list only `propext`, `Classical.choice` and `Quot.sound`. The independent [enumerator](enumerate.py) checks every grid at heights 1 to 4 by row and column distance, returning `[0, 9, 45, 441]`.

## Attribution and scope

Hardin defined the sequence in 2013. The recurrence, table and Mathar’s formulas are prior observations in the [source](https://oeis.org/A230063). This submission supplies the proof for width three. A later comparison on December 28, 2026 supersedes the original search conclusion. Quantavane had already verified the formulas using a transfer model checked separately in Python. Perez Fontelles also treated this array. The present Lean proof starts with the array count.

[Quantavane certificate](https://github.com/arhancanli/quantavane-oeis-lean/blob/5573cabb213be256f91bccd977ad554f3db77e60/entries/stage7/F2Nlf/QVOEIS/A230063.lean) · [Perez Fontelles on A230063](https://github.com/astrafala/Conjectures/blob/main/papers/12001-12500/12343-PROOF.pdf)

Independent priority and statement review are pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex selected the problem, developed the proof, wrote the Lean and Python code and ran the checks. The package contains original code. The linked OEIS and Mathlib resources retain their upstream licenses.

The original [pull request #156](https://github.com/sarveshkapre/discoveries/pull/156) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
