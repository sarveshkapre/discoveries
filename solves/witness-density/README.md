# The exact exponential rate of witness density in a strip

Sarvesh Kapre · 13 December 2026 · [Preprint v1](paper.pdf) · [BibTeX](citation.bib)

[Palomar record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000167&version=1) · [Reviewed Lean project](https://github.com/sarveshkapre/discoveries/tree/5aad820b0739930514beccf33e9d8fbce44f1ae1/witness-density) · [Comparator configuration](proof/comparator.json)

The three registered statements cover the upper estimate, a matching closed-walk construction and the sharp exponential rate. The unrestricted conjecture remains open.

In a walk with steps of size one, how close can we get to witnessing every rise if the walk has to stay in a narrow strip? [AFTD, §5, 9 December 2026](https://rainwangphy.github.io/aftd-platform/blog/2026-12-09-arxiv-2612-03291-5/) asks for the exact exponential rate. The answer for the fraction left unwitnessed is **3/5**.

## Statement

A walk consists of integers $u(0),\ldots,u(N)$ with successive differences $\pm 1$. An index $t<N$ is a rise if $u(t+1)=u(t)+1$. An earlier index $s<t$ witnesses the rise if

$$u(t)=u(s)+1, \qquad \sum_{i=s}^{t-1}(u(i)-u(s))=-1.$$

Count each witnessed rise once, even when several indices witness it. Write $U$ for all rises, $W$ for witnessed rises, $E=U-W$ and $D$ for descents. The width is the maximum height minus the minimum.

Let $e(h)$ be the infimum of $E/U$ over closed walks with $U>0$ and width at most $h+3$. For each integer $h\ge 0$,

$$\frac15\left(\frac35\right)^h\le e(h)\le\left(\frac35\right)^h.$$

Both bounds hold if we allow different endpoints, and if the length must exceed any prescribed function of $h$. Taking $h$-th roots gives the limit $3/5$. The constant factor for the infimum at each width is undetermined by these bounds.

[Chardine’s Conjecture 7.3](https://arxiv.org/abs/2612.03291) asks whether $W\le D$ on every finite walk. It remains open here. Closed walks have $U=D$ automatically. For width at most $k+1$, the proof does show that any counterexample must have length less than $(18/5)k(5/3)^k$.

## Why the exponent is sharp

AFTD gave a [Fibonacci lower bound on the unwitnessed fraction](https://rainwangphy.github.io/aftd-platform/d/recaman_strip_unwitnessed_rise_fibonacci_bound/) and [constructed neutral words](https://rainwangphy.github.io/aftd-platform/blog/2026-12-09-arxiv-2612-03291-5/) with $E/U\le(2/3)^h$. AFTD also identified the factor $3/5$ suggested by the construction. We control the overhead of its initial block and prove that no walk can improve the exponential base. The key point is that every witness window contains two successive rises at specific heights. Counting this pair makes a family of weighted prefix sums nonnegative.

| Source | Formal conclusion |
| --- | --- |
| [Walk](Walk.lean), [Charge](Charge.lean) | `Strip.balance` and `Strip.double_up` give the area identity and forced pair. `Strip.nonneg` proves the prefix inequality. |
| [Scale](Scale.lean), [Upper](Upper.lean) | `Strip.positive` combines levels. `Strip.upper` gives $U\le(9/5)(5/3)^k E$ in width $k+1$. `Strip.cutoff` bounds the length of a possible counterexample. |
| [Words](Words.lean), [Period](Period.lean), [Height](Height.lean) | The concatenation, count and height lemmas verify the construction. |
| [Realize](Realize.lean), [Lower](Lower.lean) | `Strip.Build.realize` produces arbitrarily long closed examples satisfying $m5^h E\le(m+1)3^h U$ for every positive integer $m$. |
| [Rate](Rate.lean) | `Strip.sharp` proves that $5/3$ is the least nonnegative real $r$ for which $U\le Cr^h E$ holds with one positive constant $C$ for all $h$. The Boolean parameter specifies whether closure is required. The length threshold is arbitrary. |

The finite estimates and least-base statement are formalized. The paper derives the infimum bounds, root limit and equivalent logarithmic width formula from these estimates.

## Verification

The local run used Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and the dependencies in [lake-manifest.json](lake-manifest.json). Each file was compiled from source in dependency order with `lean -DautoImplicit=false -o Module.olean Module.lean` and a cached dependency path. All ten modules passed [kernel replay](replay.txt). [Sixteen axiom reports](axioms.txt) list only `propext`, `Classical.choice` and `Quot.sound`.

With the pinned toolchain, a standard Lake reproduction from this directory is

```sh
lake exe cache get
lake build Theory
lake env leanchecker -v Walk Charge Scale Upper
lake env leanchecker -v Words Period Height
lake env leanchecker -v Realize Lower Rate
python3 -IB check.py
```

The local run used the existing cache. A fresh online download was not tested. [The Python test](check.py) compares the literal witness condition with a cumulative-area calculation on all 32,767 walks through length 14. It checks the inequalities and tests the construction up to 650,656 steps. [The output](tests.txt) reports length, rises, witnessed rises, width and the guaranteed count for each constructed example. These checks are independent of the Lean proof.

[The paper generator](paper.py) uses ReportLab and the Georgia and Arial TrueType fonts. Run `python3 paper.py` on macOS or pass a directory containing the named font files as the first argument. No fonts, third-party proof libraries or upstream papers are distributed separately in this package.

## Attribution and review

Sarvesh Kapre set the research objective. OpenAI Codex developed the counting argument, refined the analysis of AFTD’s construction, wrote the Lean proofs and tests, and drafted the preprint. This is a repository preprint awaiting human and external review. No claim of historical priority is made.
