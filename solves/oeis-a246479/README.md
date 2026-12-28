# Both column laws for forbidden complementary pairs

R. H. Hardin's [A246479](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A246/A246479.seq)
(August 27, 2014) counts words of length $n+3$ on $0,\ldots,k$.
In every block of four consecutive letters, no two distinct positions
may sum to $k$. Robert Israel proposed two uniform **column**
recurrences on November 10, 2024.

Write $a_n=T(n,k)$ and list coefficients in order of increasing lag,
so $[c_1,\ldots,c_d]$ means $a_{n+d}=\sum_{j=1}^d c_j a_{n+d-j}$.

**Theorem.** For all $n\ge1$ the following vectors work.

* Odd $k$ has $[k-2,2,k-2,1]$.
* Even $k$ has $[k-3,2,k-3,A,B,C,D,1,k-2,1]$, where

$$\begin{aligned}
A&=k^3-6k^2+15k-13,& B&=3k^2-11k+13,\\
C&=k^3-7k^2+19k-19,& D&=k^2-4k+6.
\end{aligned}$$

These include Israel's ranges $k\ge5$ odd and $k\ge6$ even.
The shorter empirical laws for $k=1,2,3,4$ also hold, respectively

$$[1],\quad [1,0,0,1],\quad [2,0,1],\quad [2,0,1,14,3,6,0,1,1].$$

The result concerns the column identities. It makes no assertion of
minimal order or of the separate row conjectures. At $n=0$ we extend
the table by counting triples with no complementary pair. All six
identities also hold with that starting value.

## The last three letters suffice

For words of length at least four the prohibited pairs are exactly
those at distances one, two or three. Check the first triple, then
forbid the complements of the latest three letters at each extension.

Put $f=1$ for even $k$ and $f=0$ for odd $k$, and $h=k+1-f$.
There are $h$ ordinary letters and $f$ special letters. The possible
special letter, written `*`, equals its own complement. Within a legal
triple it can occur only once. Write `a`, `b`, `c` for distinct ordinary
letters. Let $A,\ldots,J$ temporarily denote the continuation counts
for the following types at one fixed remaining length. The names in
the right column refer to these counts.

| Type | Suffix | Count at the next length |
|---|---|---|
| A | `aaa` | $A+(h-2)B+fI$ |
| B | `aab` or `aba` | $B+C+(h-4)D+fJ$ |
| C | `abb` | $A+(h-3)B+fI$ |
| D | `abc` | $B+C+(h-5)D+fJ$ |
| E | `*aa` | $A+(h-2)B$ |
| F | `*ab` | $B+C+(h-4)D$ |
| G | `a*a` | $E+(h-2)F$ |
| H | `a*b` | $E+(h-3)F$ |
| I | `aa*` | $G+(h-2)H$ |
| J | `ab*` | $G+(h-3)H$ |

For example, from `abc` remove the three complements. Appending `b`
or `c` gives type B or C. There are $h-5$ remaining ordinary choices
(including `a`), and the special letter, when present, gives J.
The same count with only two distinct complements gives the common B
row. Only reachable types are needed, so formal entries for impossible
types in small alphabets do not affect the argument.

## Checking identities for all lengths

Let $M$ be the displayed linear map. With no remaining letters every
legal triple has completion count 1. For a proposed coefficient vector
compute the residual

$$R=M^d\mathbf1-\sum_{j=1}^d c_j M^{d-j}\mathbf1.$$

For the odd law keep the first four coordinates and put $h=k+1,f=0$.
For the even law use all ten and put $h=k,f=1$. The residuals are
identically zero. The [Lean proof](A246479.lean) implements the small
polynomial calculation explicitly. Lists hold integer coefficients
in ascending degree. `eval_symbolic` proves that a symbolic step
evaluates to the actual transfer. `certificate` turns coefficientwise
vanishing into an equality at every alphabet size. The four smaller
checks enumerate legal starting triples for their fixed alphabets.

At the next length each residual is the sum of the residuals for
the permitted next triples. Hence it stays zero for all lengths.
Summing over starting triples proves the theorem. In Lean,
`NoComplement.T` is a finite cardinality of actual words and
`propagate` performs this last induction.

## Reproduction and credit

From this directory with Lean 4.33.1 and the pinned Mathlib run

```sh
lake exe cache get
sh reproduce.sh
python3 check_columns.py
```

Replay checks `NoComplement.odd_column`, `even_column` and
`first_column` through `fourth_column`, including kernel reduction
of the polynomial certificates and an axiom report. The independent
Python check retains the actual letters of each triple. With Hardin's
[triangle](https://oeis.org/A246479/b246479.txt) and
[ternary column](https://oeis.org/A246473/b246473.txt) as optional
inputs, `python3 check_columns.py b246479.txt b246473.txt` matched
504 entries ($1\le k\le14$, $1\le n\le36$) and all 210 ternary terms.
The table SHA-256 digests were

* `69f28601339481ac7397f555d6104fe18c55d83c00529fb65470cafd6fe75fa6`
* `e68406294d909028354a3146ff41364c077a0090c6cdca54bc6f66628d66006f`

Hardin tabulated the family. The records [A246473](https://oeis.org/A246473)
through [A246478](https://oeis.org/A246478) include empirical formulas
for single columns, with generating functions contributed by Colin
Barker for several. Israel proposed the two general coefficient vectors.
A later comparison on December 28, 2026 supersedes the original search conclusion. Shah and Ren recorded proofs of the two general parity recurrences before this submission.

[Shah on A246479](https://github.com/het4rk/OEIS-A246479-proof) · [Ren on A246479](https://github.com/Asakitan/oeis-a246479/blob/proof-v1.0.1/PROOF.md)

Independent review is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex derived the transfer,
formalized the argument, wrote the exposition and ran the checks.

The original [pull request #170](https://github.com/sarveshkapre/discoveries/pull/170) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
