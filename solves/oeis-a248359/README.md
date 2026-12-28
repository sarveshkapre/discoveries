# The least cosine cutoff always jumps by four or five

For $n\ge1$ let $a_n$ be the least **positive integer** $k$ satisfying

$$\cos(\pi/k)+1/(kn)>1.$$

Clark Kimberling recorded the jump question in
[A248359](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A248/A248359.seq) on
October 7, 2014. Václav Kotešovec observed the asymptotic slope
$c=\pi^2/2$ two days later.

**Theorem.** Every $a_n$ exists and $a_{n+1}-a_n\in\{4,5\}$.
More precisely,

$$cn-\frac1{3n}<a_n\le cn+1.$$

## Proof

Every positive integer $k>cn$ works by $1-\cos x\le x^2/2$.
This proves existence. Minimality gives the upper bound, since
otherwise $a_n-1$ would work.

Conversely, let $k$ work. Jordan's inequality gives
$1-\cos x\ge 2x^2/\pi^2$ for $0\le x\le\pi$.
Putting $x=\pi/k$ gives $k>2n$, so $k\ge3$.
For $x>0$ we also have

$$1-\cos x\ge x^2/2-x^4/24.$$

Indeed, write $t=x/2$. Combine $(\sin t-t)^2\ge0$ with
$\sin t\ge t-t^3/6$ to bound $2\sin^2t$ from below.
Substitution and the strict cutoff inequality now give

$$(cn-k)k^2<\pi^4 n/24<4.1n.$$

Since $c>4.92$ and $k^2\ge9$, this forces $k>4n$.
Substituting $k^2>16n^2$ back gives $cn-k<1/(3n)$.

The interval implies $a_{n+1}-a_n>c-1-1/(3(n+1))>3$.
For the reverse bound, $c<4.935$. If $n\ge6$, then
$1/(3n)\le1/18<5-c$, so $a_n+5>c(n+1)$ and this integer works.
For $1\le n<6$ the lower estimate gives $a_n>5n-1$, so integrality
again gives $a_n+5>c(n+1)$. This proves both bounds on the jump.

**Consequence.** The interval gives $a_1=5$. If $B_N$ counts jumps
of four among the first $N-1$ jumps, telescoping gives
$B_N=5N-a_N$. Hence

$$-1\le B_N-(5-c)N<1/(3N).$$

Both jumps occur infinitely often, with limiting frequencies $5-c$
and $c-4$ for four and five respectively.

## Verification and scope

From this directory with Lean 4.33.1 and pinned Mathlib run

```sh
lake exe cache get
sh reproduce.sh
python3 check_cutoffs.py
```

[The Lean file](A248359.lean) defines `Cut n k` by admissibility and
comparison with every positive admissible integer. `CosineCutoff.exists_cut`,
`interval` and `jumps` are checked by kernel replay and an axiom audit.
The frequency statement is the written telescoping corollary above.

The independent check scans all $k$ up to the last required cutoff.
It uses [Mathlib's 20-place bounds on π](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Real/Pi/Bounds.lean)
and rational alternating series bounds through degrees eight and ten.
At each $k$ the bounds certify the same last admissible $n$ in the
test range. This checks minimality without assuming the jump law.
With [Kimberling and Kotešovec's table](https://oeis.org/A248359/b248359.txt)
as input, `python3 check_cutoffs.py b248359.txt` agreed for $1\le n\le10000$
and found 651 fours and 9348 fives. The table's SHA-256 was
`6fe39ac0e3267b829dc9b2dd2591d78fae395ad39ef336b6112102b10cef492`.

The recorded asymptotic alone imposes no uniform bound on individual
increments. A later comparison on December 28, 2026 supersedes the original search conclusion. Sharma’s December 22 result already proves that every successive difference is four or five.

[Sharma’s earlier proof](https://github.com/AAdityaisme/open-math-problem/blob/9800e76b1113de4d74e84b69130f48e880121273/conjectures/cos-least-k/RESULT.md)

Independent priority and statement review is pending.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex developed the
argument, formalized the result, wrote the exposition and ran the checks.

The original [pull request #171](https://github.com/sarveshkapre/discoveries/pull/171) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
