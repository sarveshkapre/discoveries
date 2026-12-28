# Three continuation counts for Hardin’s repeated letters

R. H. Hardin’s [A269776](https://oeis.org/A269776), dated 4 March 2016
([fixed text](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A269/A269776.seq)), proposes a single column
recurrence for every $k\ge1$. With $T_n=T(n,k)$ it holds for **every** $n\ge1$,

$$
T_{n+3}=2kT_{n+2}-k(k-1)T_{n+1}-k^2T_n.
$$

The initial values are $T_i=(k+1)^i$ for $i=1,2,3$. The least order of an
eventual homogeneous constant-coefficient recurrence is three.

## Which letters count?

In a word on $0,\ldots,k$ record the letter on every adjacent equal pair,
including overlaps. Thus $0002122$ gives $0,0,2$. Each consecutive pair
$p,c$ in the recorded list must satisfy $c\ne p+1\bmod(k+1)$. This test
retains the previous repeat across intervening changes. The first repeat
is unrestricted. In particular, length three can only produce two repeats
if they have the same letter.

We prove more. Take any relation $R$ on $k+1$ letters which allows $p\to p$
and allows exactly $d$ successors from each $p$. Use $R$ to test the
recorded list. The numbers of valid words depend only on $k,d$. Hardin
has $d=k$, as does any rule forbidding just one nonzero cyclic offset.

## Count suffixes

Fix the current letter. For $j$ more positions let $E_j$ count completions
if no repeat has occurred. After a repeat, use $G_j$ if repeating the
current letter would be allowed and $B_j$ otherwise. Each starts at one
for the empty suffix. The following induction justifies that there are
only three counts.

* Before any repeat, changing the letter gives $k$ choices. Keeping it
  creates a repeat and leaves an allowed state because $R$ is reflexive.
* After a repeat, first classify all proposed next letters using the
  previous repeat. There are $d$ allowed and $k+1-d$ blocked. If the
  current letter was allowed, keeping it changes the remembered repeat
  but still leaves an allowed state. If it was blocked, delete that one
  option.

Consequently, with $S_j=dG_j+(k+1-d)B_j$,

$$
E_{j+1}=kE_j+G_j,\qquad G_{j+1}=S_j,\qquad B_{j+1}=S_j-B_j.
$$

Since $T_{j+1}=(k+1)E_j$ and $G_{j+2}=kG_{j+1}+dG_j$, the characteristic
polynomial is $(x-k)(x^2-kx-d)$. For example, multiplying out the recurrence
with the three initial values gives the ordinary generating function

$$
\sum_{j\ge0}T_{j+1}z^j=
\frac{(k+1)(1+(1-k)z+(1-d)z^2)}{(1-kz)(1-kz-dz^2)}.
$$

## Why the order cannot drop

Let $D_j=\det(T_{j+1+r+s})_{0\le r,s\le2}$. For length four exactly
$(k+1)(k+1-d)$ words fail, all of the form $ppcc$. Subtracting $k+1$
times the first row from the second gives $D_0=-(k+1)^3(k+1-d)^2$.
Shifting one step cycles the columns and replaces the last by the cubic
recurrence, so $D_{j+1}=-kdD_j$. For $1\le d\le k$ none vanish. A
recurrence of order at most two on any tail would force one to vanish.
The excluded case $d=k+1$ allows every word and has order one.

## Comparison and credit

* Adrian Pérez Fontelles gives fixed-column transfer arguments, for
  example [A269775, $k=7$](https://github.com/astrafala/Conjectures/blob/claude/code-setup-guidance-xit8fk/papers/12001-12500/12413-PROOF.pdf) (8 September 2026).
  Left to Solve also has the three-letter case [A269613](https://github.com/lefttosolve2/open-math-agents/pull/28612).
* The Left to Solve proofs for lengths [five](https://github.com/lefttosolve2/open-math-agents/pull/34479),
  [six](https://github.com/lefttosolve2/open-math-agents/pull/27575) and
  [seven](https://github.com/lefttosolve2/open-math-agents/pull/27582)
  use continuation counts and difference classes to treat fixed rows.
  [oneski’s dossier](https://github.com/oneski/left-to-solve-dossiers/blob/83bc45471a1833359b40be703cb11a4663eb86ef/dossiers/oeis-a269778.md) explicitly suggests the general offset question.
  The three-state calculation here works at all lengths and for regular
  reflexive relations even without a group operation.
* Searches on 28 December 2026 by entry, adjacent entries, problem wording,
  author and recurrence found no prior solution of the uniform column
  question. This comparison is open for review. The fixed cases receive
  no separate claim.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. Submitted via the sunidhiashtekar account. OpenAI Codex developed the
proof, formalization and checks.

## Reproduce

From this directory with Elan and Python 3, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_words.py
```

[Lean](A269776.lean) starts from finite functions and `List.IsChain`.
In `RepeatChain`, `column` and `column_minimal` cover the question,
`recurrence` and `hankel_formula` prove the general identities, and
`minimal` excludes every rational pair of second-order coefficients.
The displayed generating function is a written corollary. The script
checks axioms and runs `leanchecker` on Lean 4.33.1.

[Python](check_words.py) enumerates words through length five and counts
labelled states through length 24 for all 176 reflexive regular relations
on two to four letters. It tests the determinants and independently
generates the 9,999 entries of [Hardin’s table](https://oeis.org/A269776/b269776.txt)
by the cubic in antidiagonal order, comparing SHA-256 on the exact lines.
