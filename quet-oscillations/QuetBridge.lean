module

public import QuetPrecision
public import Examples

@[expose] public section

/-!
This module relates the prefix formula in the paper to the internal
oscillation function. The compared statements live in Solution.
-/

namespace Quet
open Real Filter Topology

/-- Every fixed order, absolute convergence and the two record laws. -/
theorem powers_and_records {b : ℕ → ℕ} (hb : FollowsRule b) :
    (∀ r : ℕ, Tendsto (fun n : ℕ => ((n:ℝ)^2/2-b n-approx r n)/(n:ℝ)^exponent r)
      atTop (𝓝 (coeff r)) ∧ 0 < (-1:ℝ)^r * coeff r) ∧
    (∀ n : ℕ, Summable (fun k => |term k n|)) ∧
    BothExtremes (normalized b) := by
  have H := complete hb
  exact ⟨H.1, H.2.1, H.2.2.2.2.2⟩

namespace Cut

/-- Error divided by n when using h powers and the table at n. -/
noncomputable def prefixError (b : ℕ → ℕ) (v : ℕ → ℕ → ℕ) (n h : ℕ) : ℝ :=
  ((n:ℝ)^2/2 - b n - approx h n - n*tableCorrection n (v n)) / n

/-- The change in the error as the number of powers drops from J to J−1 and J−2. -/
theorem prefix_trichotomy {b : ℕ → ℕ} (hb : FollowsRule b)
    {v : ℕ → ℕ → ℕ} (hv : ∀ n, PrefixOf n (v n) b) :
    Tendsto (fun n => prefixError b v n (budget n)) atTop (𝓝 0) ∧
    (∀ z : ℝ, ∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun i => prefixError b v (2^(l i)) (budget (2^(l i)) - 1)) atTop (𝓝 z)) ∧
    Tendsto (fun n => |prefixError b v n (budget n - 2)|) atTop atTop := by
  have he {n : ℕ} (hn : 3 ≤ n) (h : ℕ) : residual b n h = prefixError b v n h := by
    rw [prefixError, table_correct hb hn (hv n), residual]
  obtain ⟨h₀,h₁,h₂⟩ := trichotomy hb
  refine ⟨h₀.congr' ?_, ?_, h₂.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact he hn _
  · intro z
    obtain ⟨l,hl,hz⟩ := h₁ z
    refine ⟨l,hl,hz.congr' ?_⟩
    filter_upwards [hl.tendsto_atTop.eventually (eventually_ge_atTop 3)] with i hi
    exact he (hi.trans (Nat.lt_two_pow_self).le) _
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact congrArg abs (he hn _)

end Cut
end Quet
