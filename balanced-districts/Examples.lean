module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ElectionSearch

@[expose] public section

namespace LastEven

/-- The square-root envelope has excursions of at least sixth-root size. -/
theorem sixth_root (N : ℕ) : ∃ n : ℕ, N < n ∧
    (n:ℝ)^(1/6:ℝ)/6 ≤ 4*(a n:ℝ) - n - 1 - Real.sqrt (2*(n:ℝ)+1) := by
  obtain ⟨n,hlo,_,he,hu⟩ := large_surplus (N+1) (Nat.succ_pos _)
  have hN : N+1 ≤ (N+1)^3 := Nat.le_self_pow (by decide) _
  have hg : 256*(N+1)^3 ≤ (256*(N+1)^3)^2 := Nat.le_self_pow (by decide) _
  refine ⟨n,by omega,?_⟩
  have h : (n:ℝ) ≤ (6*((N+1:ℕ):ℝ))^6 := by exact_mod_cast hu
  have hi := Real.rpow_le_rpow (Nat.cast_nonneg _) h (by norm_num : (0:ℝ) ≤ 1/6)
  rw [← Real.rpow_natCast_mul (by positivity),
    show ((6:ℕ):ℝ)*(1/6:ℝ)=1 by norm_num,Real.rpow_one] at hi
  linarith only [hi,he]

end LastEven

namespace LastEven.Search

theorem cutoff_votes : votes 342 = 95 ∧ votes 343 = 95 :=
  ⟨(votes_eq (by decide)).trans value_342,(votes_eq (by decide)).trans value_343⟩

theorem initial : votes 1 = 1 := by decide

end LastEven.Search
