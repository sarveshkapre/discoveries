module

public import Mathlib

@[expose] public section

-- Adapted from the pinned Left to Solve statement. Claim names only its proposition.

/-!
# A309815: records of closeness of sqrt(2)+sqrt(x) to an integer

Source: https://oeis.org/A309815

Credit: @max-otc

Claim (Robert Israel's conjecture): with b(n) = round(sqrt 2 + sqrt (a n)), every convergent of the continued fraction of sqrt 2 other than the first one (1) equals (b(n)^2 + 2 - a(n))/(2 b(n)) for some n ≥ 1.
Conventions: offset 1. a(n) is the least positive x whose distance d(x) to the nearest integer is strictly smaller than d(a(k)) for all k < n. Convergents are GenContFract.of (√2) .convs m for m ≥ 1 (m = 0 gives 1).
Not stated here: the first part (that the value is an approximation to sqrt 2) is vague and left out.
-/

namespace OMA.S_oeis_a309815

/-- Distance from sqrt 2 + sqrt x to the nearest integer. -/
noncomputable def d (x : ℕ) : ℝ :=
  min (Int.fract (Real.sqrt 2 + Real.sqrt x)) (1 - Int.fract (Real.sqrt 2 + Real.sqrt x))

/-- Next term given the list of previous terms. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ ∀ y ∈ l, d x < d y}

/-- The list of the first n terms. -/
noncomputable def L : ℕ → List ℕ
  | 0 => []
  | n + 1 => L n ++ [next (L n)]

/-- The sequence, offset 1. -/
noncomputable def a (n : ℕ) : ℕ := next (L (n - 1))

/-- b(n) = round(sqrt 2 + sqrt (a n)). -/
noncomputable def b (n : ℕ) : ℤ := round (Real.sqrt 2 + Real.sqrt (a n))

abbrev Claim : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧
    (((b n : ℝ) ^ 2 + 2 - (a n : ℝ)) / (2 * (b n : ℝ))) = (GenContFract.of (Real.sqrt 2)).convs m

end OMA.S_oeis_a309815

/-- Among the positive integers x that set successive distance records from √2 + √x to the nearest integer, the induced rational approximations attain every continued-fraction convergent of √2 after the initial 1. -/
theorem OMA.solution : OMA.S_oeis_a309815.Claim := by
  sorry
