# A sign counterexample for the factorization poset

**Literature update.** TruReTuring exhibited a different failure on November 19. On November 27 andrheabacor posted the same 93,312 witness and a Lean proof. Krstic also reported it on November 29. Kapre’s December 5 certificate independently checks all 1,752 states. [Comparison and sources](../../PRIORITY.md#factorization-poset-sign)

Mirzavaziri and Yaqubi’s Conjecture 8 predicts that the Möbius value from the prime factorization of an integer to its one-factor factorization is either zero or has sign `(-1)^(Ω(n)+1)`. Here Ω counts prime factors with multiplicity. The order is refinement of unordered factorizations into factors at least two.

For `n = 2^7 · 3^6 = 93,312`, the prediction is nonnegative since Ω(n) = 13. The interval has **1,752 elements**, and its Möbius value is **−57**. This contradicts the sign clause. The separate vanishing claim for prime powers of exponent at least three has an earlier proof by Sam Hopkins. The growth question for absolute Möbius values remains open in this investigation. [Original conjecture, §4](https://arxiv.org/html/2611.18194v1#S4) · [Hopkins’s argument](https://mathoverflow.net/a/463198) · [Growth question](https://mathoverflow.net/q/463087)

[Read the manuscript](paper.pdf) · [LaTeX source](paper.tex)

## Mathematical checks

The [Lean model](FactorPoset.lean) represents a factorization by a sorted list. One cover merges two factors, and the transitive closure gives all coarsenings. The proof calculates the Möbius value to the top by downward recursion. The [final declarations](MobiusResult.lean) verify that the table covers the interval, give its value and size, and disprove the conjunction stated in the paper. The declarations use `propext`, `Classical.choice`, and `Quot.sound`.

The [independent integer check](check_value.py) enumerates the multiplicative partitions by divisors. It propagates sets of lower elements upward from the bottom of the poset and computes the Möbius recurrence in the opposite direction. It reads none of the Lean certificate data.

## Replay

The toolchain fixes Lean 4.33.1. The Lake manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and identifies its dependency revisions. With the pinned toolchain installed, run these commands from this directory.

```sh
lake exe cache get
lake build
python3 -I -B check_value.py
```

The [local replay transcript](verification.txt) records the build, the three declarations’ axioms, a kernel replay of the final module, and the independent calculation. The last command reports 1,752 factorizations and a Möbius value of −57. The date on the [claim record](../../catalog/records/factorization-poset-sign.md) identifies this catalog edition. Kapre directed the AI-assisted investigation and search for a counterexample. The certificate awaits external mathematical review.
