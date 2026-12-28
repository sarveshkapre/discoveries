# Gaps between numbers with no adjacent nonzero digits

Rémy Sigrist proposed on 26 October 2019 that the first differences of
[A328727](https://oeis.org/A328727) take exactly the values of Paul Barry's
[A122983](https://oeis.org/A122983) ([question snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A328/A328727.seq)).
This holds as a statement about **sets**. A122983 begins with two ones.

## A formula for every base

Fix $b\ge2$. Call a nonnegative integer valid if no two adjacent base-$b$
digits are nonzero. For consecutive valid integers $x<y$, write $y=b^k z$
with $b\nmid z$. Put $n=k$ if $z\bmod b=1$ and $n=k+1$ otherwise. Then

$$y-x=G_b(n)=\frac{b^n+c_n}{b+1},\qquad
c_n=\begin{cases}b&n\text{ even},\\1&n\text{ odd}.\end{cases}$$

Every $G_b(n)$ occurs immediately before $b^n$. In base three the values
are precisely $(3^n+2+(-1)^n)/4$ for $n\ge0$, as claimed.
For example, 3 and 6 both end in one ternary zero, but $3=10_3$ has gap
1 from 2 and $6=20_3$ has gap 3 from 3.

## Proof

Group valid numbers by the prefix $u$ left after dropping one digit.
For each valid $u$ the block is exactly

$$bu,\ldots,bu+C(u),\qquad C(u)=
\begin{cases}b-1& b\mid u,\\0& b\nmid u.\end{cases}$$

Within a block, each gap is 1. Across blocks, an adjacent pair comes
from an adjacent pair of prefixes $u<v$ by taking the last member of
one block and the first of the next. Conversely this always gives
an adjacent pair. Thus lifting sends a gap $g$ to $bg-C(u)$.

Track also the assertion that the left endpoint has units digit zero
exactly when $n$ is even. Within a block this holds with $n=0$ for a
step from digit 0 to 1, and $n=1$ for every other step. Both give gap 1.
Lifting adds a trailing zero to the right endpoint, incrementing $n$.
It switches the left endpoint's units digit between zero and nonzero.
For even $n$ the new gap is $bG_b(n)-(b-1)$, and for odd $n$ it is
$bG_b(n)$. Both are $G_b(n+1)$.

Dividing different-block endpoints by $b$ decreases the positive right
endpoint. Induction proves the classification. Repeatedly lifting $(0,1)$
proves occurrence at every power, so the set equality goes both ways.

## Verification and prior work

From this directory with elan and Python 3, run

```sh
lake exe cache get
sh reproduce.sh
python3 check_gaps.py
```

[Lean](A328727.lean) expresses adjacency by excluding every intermediate
valid integer. `DigitGaps.classify` proves the individual rule, `occurs`
gives a witness for each exponent, `spectrum` characterizes the set in
any base and `ternary` uses the literal signed expression from A122983.
The Python check scans 26,596 gaps in bases 2 through 12 and compares
all 10,923 ternary values below $3^{13}$ with the digest of
[Sigrist's table](https://oeis.org/A328727/b328727.txt).

Jeffrey Shallit and N. J. A. Sloane recorded the binary formula in
[A129761](https://oeis.org/A129761) in 2018. See also the binary suffix
argument in [this note on Zeckendorf words](https://github.com/NikitaMGrimm/math/blob/cefeb22d4035eeac6d5189489d1109b55fa3f416/notes/binary-zeckendorf-prefix-words.md).
In binary the first nonzero digit is always 1. Higher bases require the
second case in the definition of $n$. Searches on 28 December 2026 by
identifier, ternary gaps and generalized fibbinary differences found no
earlier proof of Sigrist's ternary assertion. Independent review is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the general
proof, formalization, check and exposition.

The original [pull request #204](https://github.com/sarveshkapre/discoveries/pull/204) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
