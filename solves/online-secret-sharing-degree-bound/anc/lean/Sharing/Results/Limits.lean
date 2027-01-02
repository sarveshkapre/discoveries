import Sharing.Results.Fractions
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The two leading constants

Use n = m+5 so the lower and upper estimates apply at every index.
The bounds are on suprema. No optimizing schemes are assumed to exist.
-/
namespace OnlineSharing
open Filter Topology
noncomputable section

private theorem squeeze_pair {a : ℝ} (u v : ℕ → ℝ)
    (cap : ∀ m : ℕ, 1 / a ≤ u m ∧ u m ≤ v m ∧
      v m ≤ 1 / a + (3/a) / ((m:ℝ)+2)) :
    Tendsto u atTop (𝓝 (1/a)) ∧ Tendsto v atTop (𝓝 (1/a)) := by
  have zero : Tendsto (fun m : ℕ ↦ (3/a) / ((m:ℝ)+2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (3/a)).comp (tendsto_add_atTop_nat 2)
  have low : Tendsto (fun _ : ℕ ↦ 1 / a) atTop (𝓝 (1 / a)) := tendsto_const_nhds
  have high := low.add zero
  rw [add_zero] at high
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le low high (fun m ↦ (cap m).1)
    (fun m ↦ (cap m).2.1.trans (cap m).2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le low high
      (fun m ↦ (cap m).1.trans (cap m).2.1) (fun m ↦ (cap m).2.2)⟩

theorem additive_limits :
    Tendsto (fun m : ℕ ↦ ((m:ℝ)+5) * universalSaving (m+5)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun m : ℕ ↦ ((m:ℝ)+5) * informedSaving (m+5)) atTop (𝓝 (1/2)) := by
  apply squeeze_pair
  intro m
  obtain ⟨l,mid,u⟩ := bounds (n:=m+5) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat,show 2*((m:ℝ)+5)-6 = 2*(m+2) by ring] at u
  rw [Nat.cast_add,Nat.cast_ofNat,show 2*((m:ℝ)+5)-4 = 2*m+6 by ring] at l
  have h : 0 ≤ (m:ℝ)+5 := by positivity
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left l h),mul_le_mul_of_nonneg_left mid h,
    le_trans (mul_le_mul_of_nonneg_left u h) ?_⟩
  · field_simp; linarith
  field_simp; linarith

theorem relative_limits :
    Tendsto (fun m : ℕ ↦ ((m:ℝ)+5) * universalFraction (m+5)) atTop (𝓝 (1/4)) ∧
    Tendsto (fun m : ℕ ↦ ((m:ℝ)+5) * informedFraction (m+5)) atTop (𝓝 (1/4)) := by
  apply squeeze_pair
  intro m
  obtain ⟨l,mid,u⟩ := fractions (n:=m+5) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat,show 4*((m:ℝ)+5)-12 = 4*(m+2) by ring] at u
  rw [Nat.cast_add,Nat.cast_ofNat,show 4*((m:ℝ)+5)-4 = 4*m+16 by ring] at l
  have h : 0 ≤ (m:ℝ)+5 := by positivity
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left l h),mul_le_mul_of_nonneg_left mid h,
    le_trans (mul_le_mul_of_nonneg_left u h) ?_⟩
  · field_simp; linarith
  field_simp; linarith

end
end OnlineSharing
