# Universal maximizers of weighted divisor sums

**Sunidhi Ashtekar and Sarvesh Kapre** · Preprint v1 · 20 December 2026

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Complete proof](Proof.lean#L620-L652) · [Analytic lemma and certificates](Comparison.lean) · [Kernel replay](replay.txt) · [Independent arithmetic check](check.py) · [BibTeX](citation.bib) · [Checksums](SHA256SUMS)

For each real $k\le 0$, can we choose a real $e>0$ so that $\sigma_k(x)/x^e$ reaches its global maximum over the positive integers at $x=n$? Ties are allowed. The exponent may depend on $k$.

Theorem 1 gives exactly **1, 2, 6, 12, 60, 2520, 720720**. In particular, 120 fails at $k=-10$ while 2520 works for every $k\le0$. This contradicts the initial-segment conjecture in [Hal M. Switkay’s 4 November 2019 comment](https://oeis.org/A328549).

The key step is Lemma 2. It reduces a continuum of inequalities to two tests. An integer must maximize the penalized divisor count at zero and must be a least common multiple of the integers from 1 through some index. Neither the finite search nor a list from OEIS is assumed to be exhaustive. The argument on page 4 proves the cutoff.

## What came before

- [Ashtekar’s submission](https://github.com/lefttosolve2/open-math-agents/pull/228690) and [archived proof](../sunidhiashtekar/solves/left-to-solve/proofs/oeis-a328549.lean) give a missing integer, 321,253,732,800, for the four record conditions. The [earlier joint note](../sunidhiashtekar/manuscripts/2026-12-11-results.md) explains the scope. The [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/c657810a3ea7a7d985b9af17f3e51464e192004b/statements/oeis-a328549.lean) and [the other merged proof](https://github.com/lefttosolve2/open-math-agents/blob/8c42c970888faeac4e9510426f8ae2070c571103/proofs/oeis-a328549.lean) concern completeness of that list. This paper tackles the separate question about every nonpositive real exponent. It imports no proof code from those submissions.
- The fixed-parameter theory goes back to Ramanujan. The [ordinary highly composite intersection](https://oeis.org/A095921) includes 840. It fails the stronger zero test here. See [superior highly composite numbers](https://oeis.org/A002201) and the references in the paper.
- The 20 December check covered the [entry and its comments](https://github.com/oeis/oeisdata/blob/main/seq/A328/A328549.seq), related OEIS entries, GitHub submissions and web searches for the question, the seven integers and generalized superior highly composite numbers. No earlier solution to the all-exponents question was located. Priority remains unconfirmed.

## End-to-end verification

**20 December 2026.** The published v1 PDF describes the partial verification available at its release. The subsequent [complete proof](Proof.lean) imports the original [supplement](Comparison.lean) unchanged. The two files prove both assertions of Theorem 1 in Lean 4.33.1. The archive keeps the [original edition](https://github.com/sarveshkapre/discoveries/tree/e79c57fcf803a6f2fd67171271636858266dbec4/collaborations/switkay-divisor-maxima) intact.

| Declaration in Switkay | Mathematical content |
| --- | --- |
| [classification](Proof.lean#L635-L647) | For each positive integer, equivalence of the real-exponent condition and membership in the explicit list. The statement uses the divisor sum directly. |
| [two_tests](Proof.lean#L620-L632) | Equivalence with the universal property of the LCM together with the penalized divisor-count test. |
| [gap](Proof.lean#L650-L652) | 120 fails and 2520 succeeds. |
| [global_iff](Proof.lean#L53) and [fits_iff](Proof.lean) | Passage from the multiplicative objective to ordered local scores. |
| [power_order](Proof.lean#L273) | A strict inversion of the prime powers violates the score ordering at some integer parameter, using explicit bounds. |
| [compare_slopes](Comparison.lean#L121) and [endpoints](Proof.lean#L468) | The convex comparison and its application to arbitrary real parameters. |
| [only_seven and all_seven](Proof.lean#L521-L607) | The bound for the infinite tail, the exact excluded intervals and every positive case. |

The [verification log](replay.txt) records a clean build with warnings treated as errors and a separate leanchecker replay of both modules. All eight printed axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. No native decision procedure or custom axiom is used. The [Python check](check.py) independently reconstructs the finite table and the comparison of 60, 120 and 840. The formal proof is independent of the Python output.

### Reproduction

Use Lean 4.33.1 with [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). In a clean local copy of this directory, start with that prebuilt Mathlib and its dependencies on `LEAN_PATH`. The source files are self-contained apart from those libraries. Use Python 3.9 or later for the separate arithmetic test.

```sh
set -e
shasum -a 256 -c SHA256SUMS
python3 -IB check.py
export LEAN_PATH=".:$LEAN_PATH"
for mod in Comparison Proof; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "$mod"
done
```

Git blobs for the checked source files are `cec5c7f4808d51acffc6efea00282b3b1eae590f` (Comparison) and `67abb12ef8fd60470c3a6a111cbaa309dd0e25ca` (Proof). The original paper can be rebuilt with `tectonic paper.tex`. The checksums identify the distributed files.

### Contributions and review

Sunidhi Ashtekar’s earlier counterexample motivated this study. Sarvesh Kapre directed the search for a separate result and the joint preprint. OpenAI Codex developed the classification, drafted the argument and wrote the checks. The four record conditions alone do not give the required uniformity, as 120 illustrates. Model inference cost is unavailable. This edition is a preprint. No independent review or journal acceptance is claimed.
