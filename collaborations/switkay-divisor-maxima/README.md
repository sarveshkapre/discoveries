# Universal maximizers of weighted divisor sums

**Sunidhi Ashtekar and Sarvesh Kapre** · Preprint v1 · 20 December 2026

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](Comparison.lean) · [Independent arithmetic check](check.py) · [BibTeX](citation.bib) · [Checksums](SHA256SUMS)

For each real $k\le 0$, can we choose a real $e>0$ so that $\sigma_k(x)/x^e$ reaches its global maximum over the positive integers at $x=n$? Ties are allowed. The exponent may depend on $k$.

Theorem 1 gives exactly **1, 2, 6, 12, 60, 2520, 720720**. In particular, 120 fails at $k=-10$ while 2520 works for every $k\le0$. This contradicts the initial-segment conjecture in [Hal M. Switkay’s 4 November 2019 comment](https://oeis.org/A328549).

The key step is Lemma 2. It reduces a continuum of inequalities to two tests. An integer must maximize the penalized divisor count at zero and must be a least common multiple of the integers from 1 through some index. Neither the finite search nor a list from OEIS is assumed to be exhaustive. The argument on page 4 proves the cutoff.

## What came before

- [Ashtekar’s submission](https://github.com/lefttosolve2/open-math-agents/pull/228690) and [archived proof](../sunidhiashtekar/solves/left-to-solve/proofs/oeis-a328549.lean) give a missing integer, 321,253,732,800, for the four record conditions. The [earlier joint note](../sunidhiashtekar/manuscripts/2026-12-11-results.md) explains the scope. The [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/c657810a3ea7a7d985b9af17f3e51464e192004b/statements/oeis-a328549.lean) and [the other merged proof](https://github.com/lefttosolve2/open-math-agents/blob/8c42c970888faeac4e9510426f8ae2070c571103/proofs/oeis-a328549.lean) concern completeness of that list. This paper tackles the separate question about every nonpositive real exponent. It imports no proof code from those submissions.
- The fixed-parameter theory goes back to Ramanujan. The [ordinary highly composite intersection](https://oeis.org/A095921) includes 840. It fails the stronger zero test here. See [superior highly composite numbers](https://oeis.org/A002201) and the references in the paper.
- The 20 December check covered the [entry and its comments](https://github.com/oeis/oeisdata/blob/main/seq/A328/A328549.seq), related OEIS entries, GitHub submissions and web searches for the question, the seven integers and generalized superior highly composite numbers. No earlier solution to the all-exponents question was located. Priority remains unconfirmed.

## Verification scope

The [Lean supplement](Comparison.lean) is a partial formalization. It uses Mathlib and no unchecked computation. All five printed axiom reports contained only `propext`, `Classical.choice` and `Quot.sound`.

| Lean declaration in Switkay | Scope |
| --- | --- |
| `compare_slopes` | Lemma 2 for all positive parameters, stated using slopes of the two primitives. Includes the convexity and nested-interval arguments. |
| `gap120` | The strict logarithmic inequality at parameter 10 on page 3. |
| `tail` | Bertrand’s prime and the exponential inequality for every integer $h\ge6$. |
| `positive_rows` | Exact LCMs and integer bounds at all primes through the next prime for the eight passing indices above 1. |
| `negative_rows` | Strict reversed pairs of prime-power inequalities throughout the six excluded ranges. |

The paper supplies the multiplicative reduction, asymptotic necessity, translation into slope and integer comparisons, and final classification. The full statement of Theorem 1 has no end-to-end Lean verification here. The independent Python program searches for rational separators from the LCMs, checks all 127 indices, and computes the three divisor sums for the gap example exactly.

### Reproduction

Use Lean 4.33.1 with [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From this folder with those dependencies on `LEAN_PATH`, run the following commands in a local working copy. Python requires version 3.9 or later.

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB check.py
lean -o Comparison.olean Comparison.lean
LEAN_PATH=".:$LEAN_PATH" leanchecker Comparison
```

The recorded run took 7.4 seconds for Lean and 10.8 seconds for replay with prebuilt dependencies. The Lean source has Git blob ID `cec5c7f4808d51acffc6efea00282b3b1eae590f`. The paper can be rebuilt with `tectonic paper.tex`. The checksums identify the distributed edition.

### Contributions and review

Sunidhi Ashtekar’s earlier counterexample motivated this study. Sarvesh Kapre directed the search for a separate result and the joint preprint. OpenAI Codex developed the classification, drafted the argument and wrote the checks. The four record conditions alone do not give the required uniformity, as 120 illustrates. Model inference cost is unavailable. This edition is a preprint. No independent review or journal acceptance is claimed.
