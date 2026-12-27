# A positive factorial limit for Hanna’s logarithmic recurrence

**Related congruences.** The [literature review](../../PRIORITY.md#oeis-a396846-mod-three) credits the earlier proofs of A396846 and A397245 modulo three. The factorial limit is a different statement.

Paul D. Hanna observed that the terms of [OEIS A396846](https://oeis.org/A396846) appeared to approach a finite, nonzero constant after division by $4^n n!(n+1)!$. The [formal theorem](GeneratingSeries.lean) proves that limit exists and is strictly positive from Hanna’s defining power-series identity.

After normalization, the terms increase from index two. The two end terms of the coefficient recurrence supply most of each new term. Bounds on the intervening binomial weights and an exact calculation at index 64 give an upper bound valid at every subsequent index. Monotone convergence then gives the limit.

## Companion note: two congruences modulo three

The [note (TeX)](paper.tex) proves Hanna’s mod-three conjectures for A396846 and [A397245](https://oeis.org/A397245). The first sequence is 1 at powers of three and 0 elsewhere. A397245 is 2 exactly when the index plus two is a sum of distinct powers of three. [Congruences.lean](Congruences.lean) verifies both stated conjectures for the original integer recurrence, with no index bound. The note also classifies when A397245 is 0 or 1. The [finite checker](check_congruences.py) checks the full classifications through 4,096; it is not used by either Lean proof.

For A397245, [Volkopat’s earlier Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/33222) covers both nonzero residues. [Left to Solve](https://lefttosolve.com/p/oeis-a397245) classifies it as a known result. The residue-two proof here is a separate formalization.

The previously formalized mod-eight result is due to [TrureTuring](https://www.trureturing.org/research/oeis-a396846-logarithmic-quarter-normalization-mod-eight/) and is not claimed here.

## Replay the proof

The package pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run

```sh
lake exe cache get
lake build
for module in Source Weights Convergence FactorialLimit GeneratingSeries Congruences; do
  lake env leanchecker "$module" || exit 1
done
python3 -IB check.py
python3 -IB check_congruences.py
```

[GeneratingSeries.lean](GeneratingSeries.lean) connects the formal logarithm to the coefficient recurrence. [FactorialLimit.lean](FactorialLimit.lean) proves positive convergence for that recurrence. The final declaration is `HannaFactorial.hanna_factorial_limit_original`. Both limit theorems use `propext`, `Classical.choice` and `Quot.sound`.

The [integer checker](check.py) reproduces sixteen initial coefficients and eight companion coefficients. It also verifies the inequality at index 64 used by the proof. A separate comparison matched all 400 coefficients in [Hanna’s table](https://oeis.org/A396846/b396846.txt).

Sarvesh Kapre directed the investigation in a personal capacity. OpenAI Codex assisted with the proof, Lean formalization and computation.
