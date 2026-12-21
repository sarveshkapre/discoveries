import GrowthTheorem
import Spectral

/-! The growth theorem for initial-permutable binary words.

The original definition counts words of length 2k+1, starting in 1 and
obeying the odd-prefix equations. Thus the paper's a(n) has k = n-1.
The new argument applies directly to this definition.
-/
namespace InitialPermutable.Swap
open Real Filter Topology Asymptotics
noncomputable section

def a (n : ℕ) : ℝ := originalCount (n-1)
theorem a_pos (n : ℕ) : 0 < a n := by rw [a,original_eq]; exact cpos _

theorem normalized_log :
    Tendsto (fun n : ℕ => log (a n) / n) atTop (𝓝 entropy) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [a,Nat.add_sub_cancel,original_eq,Nat.cast_add,Nat.cast_one,sizeLog,add_zero]
    using shifted (f := sizeLog) rate_lim 0 1

theorem growth_form : ∃ e : ℕ → ℝ, e =o[atTop] (fun n : ℕ => (n:ℝ)) ∧
    ∀ n : ℕ, a n = growth ^ ((n:ℝ) + e n) := by
  have hg : 1 < growth := lt_trans (by norm_num) numerical.1
  have ht : 0 < entropy := by simpa [growth] using log_pos hg
  refine ⟨fun n => log (a n) / entropy - n, ?_, ?_⟩
  · refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with k hk
      exact fun he => False.elim ((by positivity : (k:ℝ) ≠ 0) he)
    have hl := (normalized_log.div_const entropy).sub (tendsto_const_nhds (x := (1:ℝ)))
    rw [div_self ht.ne',sub_self] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change log (a n) / n / entropy - 1 = (log (a n) / entropy - n) / n
    field_simp
  · intro n
    rw [growth,Real.rpow_def_of_pos (exp_pos _),log_exp,add_sub_cancel,
      mul_div_cancel₀ _ ht.ne',Real.exp_log (a_pos n)]

/-- Main theorem, including the matrix order, positivity and radius bounds. -/
theorem initial_permutable_growth :
    1.624 < growth ∧ growth < 1.628 ∧
    Tendsto (fun n : ℕ => a n ^ (1/(n:ℝ))) atTop (𝓝 growth) ∧
    (∃ e : ℕ → ℝ, e =o[atTop] (fun n : ℕ => (n:ℝ)) ∧
      ∀ n : ℕ, a n = growth ^ ((n:ℝ) + e n)) ∧
    ∀ h : ℕ, 1 ≤ h →
      Fintype.card (State h) = 2^h ∧ (∀ p q, 0 < B h p q) ∧
      let ρ := (spectralRadius ℂ (complexB h)).toReal
      ρ ^ (1 / (2:ℝ)^h) ≤ growth ∧ growth ≤ ρ ^ (1 / ((2:ℝ)^h-1)) :=
  ⟨numerical.1,numerical.2,growth_limit,growth_form,fun h hh =>
    ⟨state_size h,(positive_blocks h).1,spectral_bounds h hh⟩⟩

#print axioms growth_limit
#print axioms matrix_step
#print axioms spectral_bounds
#print axioms initial_permutable_growth
end
end InitialPermutable.Swap
