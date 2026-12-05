# A positive factorial limit for Hanna’s logarithmic recurrence

Paul D. Hanna observed that the terms of [OEIS A396846](https://oeis.org/A396846) appeared to approach a finite, nonzero constant after division by $4^n n!(n+1)!$. The [formal theorem](GeneratingSeries.lean) proves that limit exists and is strictly positive from Hanna’s defining power-series identity.

After normalization, the terms increase from index two. The two end terms of the coefficient recurrence supply most of each new term. Bounds on the intervening binomial weights and an exact calculation at index 64 give an upper bound valid at every subsequent index. Monotone convergence then gives the limit.

## Replay the proof

The package pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run

```sh
lake exe cache get
lake build
for module in Source Weights Convergence FactorialLimit GeneratingSeries; do
  lake env leanchecker "$module" || exit 1
done
python3 -IB check.py
```

[GeneratingSeries.lean](GeneratingSeries.lean) connects the formal logarithm to the coefficient recurrence. [FactorialLimit.lean](FactorialLimit.lean) proves positive convergence for that recurrence. The final declaration is `HannaFactorial.hanna_factorial_limit_original`. Both limit theorems use `propext`, `Classical.choice` and `Quot.sound`.

The [integer checker](check.py) reproduces sixteen initial coefficients and eight companion coefficients. It also verifies the inequality at index 64 used by the proof. A separate comparison matched all 400 coefficients in [Hanna’s table](https://oeis.org/A396846/b396846.txt).

Sarvesh Kapre directed the investigation in a personal capacity. OpenAI Codex assisted with the proof, Lean formalization and computation.
