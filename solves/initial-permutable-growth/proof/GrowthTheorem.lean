import PressureBounds
import TreeCheck
namespace InitialPermutable.Swap
open Real Filter Topology
noncomputable section

theorem integer_margins :
    0 < lowerInt ∧ 0 < upperInt ∧ 1624^256 < lowerInt * 1000^256 ∧
      upperInt * 1000^255 < 1628^255 := by
  decide +kernel

theorem numerical : (1.624:ℝ) < growth ∧ growth < 1.628 := by
  obtain ⟨v,hv⟩ := inequalities
  obtain ⟨hL,hU,h₁,h₂⟩ := integer_margins
  obtain ⟨ha,hb⟩ := pressure_cert hL hU hv
  obtain ⟨hc,hd⟩ := pressure_bounds 8
  norm_num at hc hd
  have hl : (1.624:ℝ)^256 < lowerInt := by
    rw [show (1.624:ℝ) = 1624 / 1000 by norm_num, div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast h₁
  have hu : (upperInt:ℝ) < 1.628^255 := by
    rw [show (1.628:ℝ) = 1628 / 1000 by norm_num, div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast h₂
  have hl' := log_lt_log (by positivity) hl
  have hu' := log_lt_log (by positivity) hu
  rw [log_pow] at hl' hu'
  norm_num only [Nat.cast_ofNat] at hl' hu'
  constructor
  · rw [growth,← log_lt_log_iff (by norm_num) (exp_pos _),log_exp]
    linarith
  · rw [growth,← log_lt_log_iff (exp_pos _) (by norm_num),log_exp]
    linarith

theorem growth_theorem :
    ∃ L : ℝ, 1.624 < L ∧ L < 1.628 ∧
      Tendsto (fun n : ℕ => (originalCount (n-1) : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 L) :=
  ⟨growth,numerical.1,numerical.2,growth_limit⟩
#print axioms integer_margins
#print axioms growth_theorem
end
end InitialPermutable.Swap
