# A cube law for reciprocals of fourth-root gaps

Clark Kimberling’s [A184628](https://oeis.org/A184628), dated January 18, 2011, records an empirical cube law and recurrence. The [source snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A184/A184628.seq) starts at 1. Using $\{r\}=r-\lfloor r\rfloor$, the full answer for this sequence is

$$
a(n)=\left\lfloor\frac{1}{\{(n^4+4)^{1/4}\}}\right\rfloor
=\begin{cases}2& n=1,\\ n^3& n\ge2.\end{cases}
$$

It follows for every $n\ge6$ that

$$
a(n)=4a(n-1)-6a(n-2)+4a(n-3)-a(n-4).
$$

The separate comparison R. J. Mathar proposed with the seventh-power divisibility sequence [A066023](https://oeis.org/A066023) would require information about that sequence. This proof makes no claim about it.

## A uniform estimate

Take any real $x,h>0$, and let $d=(x^4+h)^{1/4}-x>0$. Factor the difference of fourth powers to obtain $h=dD$ with

$$
D=4x^3+6x^2d+4xd^2+d^3.
$$

Instead of estimating the root term by term, subtract the leading approximation after reciprocation. This gives

$$
0<\frac1d-\frac{4x^3}{h}
=\frac{6x^2+4xd+d^2}{D}<\frac{3}{2x}.
$$

For the last comparison, clearing positive denominators leaves
$3D-2x(6x^2+4xd+d^2)=10x^2d+10xd^2+3d^3>0$.

If $x=n\ge2$ is integral and $4n^3/h=m$ is a positive integer, then $m<1/d<m+1$. In particular $d<1$, so the fractional part really is $d$. Taking $h=4$ gives $m=n^3$. For $n=1$, the inequalities $4/3<5^{1/4}<3/2$ give $2<1/d<3$. The fourth difference of the cubic vanishes as soon as all five arguments are at least 2.

## Verification

Run from this directory with elan and Python 3.

```sh
lake exe cache get
sh reproduce.sh
python3 check_bounds.py
```

The [Lean proof](A184628.lean) defines the positive fourth root by real exponentiation and uses `Int.fract` and the integer floor. In namespace `QuarticGap`, `reciprocal_estimate` is the uniform real inequality and `integral_main_term` gives the floor criterion. The declarations `first`, `cube` and `recurrence` state the results for the original sequence. All are unconditional apart from the displayed index or positivity hypotheses.

The script compiles with Lean 4.33.1, uses [pinned Mathlib](lakefile.toml), prints the axioms and replays the module with `leanchecker`. All five reports list only `propext`, `Classical.choice` and `Quot.sound`. [The separate check](check_bounds.py) clears denominators and takes fourth powers over the integers for $1\le n\le10000$ and $n=10^{100}+1$. It uses no floating-point root computations.

## Prior work and credit

Bruno Berselli gave arguments for the increments 1 and 2 in [A184536](https://oeis.org/A184536) and [A184537](https://oeis.org/A184537). Robert Israel gave the same size of error bound for increment 10 in [A184634](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A184/A184634.seq) in 2019. Ray Chandler supplied a table and a recurrence implementation for A184628. Credit for the conjectured formula belongs to the source. This submission gives a uniform algebraic proof and applies it to the increment 4. A later comparison on December 28, 2026 supersedes the original search conclusion. Aaditya Sharma’s collection gives the cubic law, the exceptional index and the recurrence.

[Earlier cubic law](https://github.com/AAdityaisme/open-math-problem/blob/9800e76b1113de4d74e84b69130f48e880121273/conjectures/fracroot-floor/RESULT.md)

Priority and statement alignment await independent review.

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the research. OpenAI Codex selected the problem, developed the proof, wrote the Lean and Python files and ran the checks. This package contains original code. OEIS and Mathlib are linked or referenced dependencies with their respective licenses retained upstream.

The original [pull request #155](https://github.com/sarveshkapre/discoveries/pull/155) came from the GitHub account @sunidhiashtekar. The joint credit supersedes the single-person attribution in the earlier records.
