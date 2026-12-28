# A recurrence for the strict-ratio sequence S(4,8)

Start with $a_0=4$, $a_1=8$. Take $a_{n+2}$ to be the least integer $t$
with $t/a_{n+1}>a_{n+1}/a_n$. [Richard K. Guy’s A019479](https://oeis.org/A019479)
lists a conjectural recurrence and an empirical generating function from
Colin Barker (February 4, 2012). Both hold from the start. In fact,

$$a_{n+3}=2a_{n+2}+a_n-1\qquad(n\ge0).$$

## A certificate for every rounding decision

Define $v$ by the affine law above with $v_0=4,v_1=8,v_2=17$. To certify
the rounding, measure the distance from equality by

$$D_n=v_nv_{n+2}-v_{n+1}^2,\qquad G_n=v_n-D_n.$$

We need $D_n>0$ and $G_n\ge0$. These imply $v_n>0$. Then $v_{n+2}$
satisfies the strict ratio test and $v_{n+2}-1$ fails it. Equality in
the second bound really occurs at $n=0$, when $8^2/4=16$.

Put $E_n=D_{n+3}-2D_{n+2}-D_n$. Substituting the affine law and collecting
terms gives $E_{n+3}=E_n-2E_{n+1}$. The three resulting recurrences are

$$\begin{aligned}
E_{n+3}&=E_n-2E_{n+1},\\
D_{n+3}&=2D_{n+2}+D_n+E_n,\\
G_{n+3}&=2G_{n+2}+G_n-1-E_n.
\end{aligned}$$

For every $n\ge7$ we have

$$-2^n\le E_n<2^n,\qquad D_n\ge2^n,\qquad G_n\ge2^n.$$

Here are the three starting rows.

| $n$ | $E_n$ | $D_n$ | $G_n$ |
| ---: | ---: | ---: | ---: |
| 7 | 7 | 639 | 225 |
| 8 | 224 | 1424 | 481 |
| 9 | −117 | 3009 | 1192 |

For the induction, $|E_{n+3}|\le5\cdot2^n<2^{n+3}$. Both $D_n+E_n$
and $G_n-1-E_n$ are nonnegative by integrality. Thus the other two
quantities at $n+3$ are at least twice their values at $n+2$. A direct
check of $0\le n<7$ finishes the certificate.

The minimum is unique at each step, so $a=v$. Subtract consecutive
affine relations to get $a_{n+4}=3a_{n+3}-2a_{n+2}+a_{n+1}-a_n$.
With the first four terms $4,8,17,37$ this is exactly

$$(1-3X+2X^2-X^3+X^4)\sum_{n\ge0} a_n X^n=4-4X+X^2-2X^3.$$

## Source comparison

* [OEIS snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A019/A019479.seq), including the quantifier over integers and the strict inequality.
* [Shallit, problems B-686 and B-687](https://www.fq.math.ca/Scanned/29-1/elementary29-1.pdf#page=2) (1991) gives this rule with other starting values.
* [Boyd, 1993, annotated version](https://www.researchgate.net/publication/262181133_Linear_recurrence_relations_for_some_generalized_Pisot_sequences_-_annotated_with_corrections_and_additions) discusses generalized Pisot sequences. His survey range includes $(4,8)$ and used initial terms to detect candidate recurrences. His example $S(8,55)$ shows the danger of extrapolation. The survey describes candidate detection for this range.
* [Ekhad, Sloane and Zeilberger’s proof collection](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/pisot.html) covers extensive nearest-integer experiments. That rounding rule differs here even at the first step. [Irvine’s implementation](https://github.com/archmageirvine/joeis/blob/c00ff6139a9b43e26eef44e9c7fbc44375bc8fe3/src/irvine/oeis/a019/A019479.java) uses the strict rule.

The formulas predate this submission. The contribution is the integer
certificate and Lean proof from the minimum rule. Searches for A019479,
S(4,8), Shallit sequences, generalized Pisot recurrences and the initial
terms on December 28, 2026 covered OEIS, GitHub, web results, Crossref
and DataCite. No earlier exact proof was located. Historical priority and
independent review remain open.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the certificate,
formalized the proof and prepared the checks and exposition.

## Replay

From this directory with elan and Python 3, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_ratios.py
```

Lean 4.33.1 checks `StrictPisot.slack`, `follows`, `unique`, `recurrence` and
`series`. The audit lists only `propext`, `Classical.choice` and `Quot.sound`
and replays the module with `leanchecker`. The independent integer-division
test covers $n=0,\ldots,5000$. With [Barker’s table](https://oeis.org/A019479/b019479.txt)
downloaded, `python3 check_ratios.py b019479.txt` also compares all 1,001
published terms. Both tests passed. The all-index guarantee comes from Lean.

The original [pull request #193](https://github.com/sarveshkapre/discoveries/pull/193) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
