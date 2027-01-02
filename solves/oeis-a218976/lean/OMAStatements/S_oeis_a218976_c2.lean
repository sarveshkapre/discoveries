import Mathlib

/-!
# Strictly increasing recurrence for OEIS A218976

Source: https://github.com/lefttosolve2/open-math-agents/blob/5b9a76484796978e6ec201a5390b40427b4f9b44/statements/oeis-a218976-c2.lean
Statement by GuillaumeBAUD-coder, Apache-2.0. Copyright 2026 Guillaume Baud
and the Left to Solve contributors. The original introduction and open
theorem have been omitted. All three definitions are unchanged.
-/

namespace OMA.S_oeis_a218976_c2

/-- `10^(2 + ∑ ⌊k/d⌋)`, with the sum over `d` in `l`, divides `(k+9)!` for all `k > 0`. -/
def Admissible (l : List ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → 10 ^ (2 + (l.map fun d => k / d).sum) ∣ (k + 9).factorial

/-- The list of the first `m` terms. Each new term is the smallest integer that is larger than
all earlier terms and keeps the list admissible. -/
noncomputable def f : ℕ → List ℕ
  | 0 => []
  | m + 1 => f m ++ [sInf {x : ℕ | 0 < x ∧ (∀ y ∈ f m, y < x) ∧ Admissible (f m ++ [x])}]

/-- A218976, counted from `n = 1`. -/
noncomputable def a (n : ℕ) : ℕ := (f n).getD (n - 1) 0

end OMA.S_oeis_a218976_c2
