import Sharing.Graph.Optimum
import Sharing.General.Price

/-! # The finite interval and a fixed-symbol consequence -/
namespace OnlineSharing
open Hyper
noncomputable section

/-- Unlike the upper bound on the right, the middle cap uses the fact
that reports cannot reveal which final family will be requested. -/
theorem guarantees {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    1 / (2 * (n:ℝ) - 4) ≤ universalSaving n ∧
    universalSaving n ≤ 4 / (8 * (n:ℝ) - 23) ∧
    4 / (8 * (n:ℝ) - 23) < 1 / (2 * (n:ℝ) - 6) ∧
    universalSaving n ≤ informedSaving n ∧
    informedSaving n ≤ 1 / (2 * (n:ℝ) - 6) :=
  ⟨(bounds (by omega)).1,(universal_cap hn).1,(universal_cap hn).2,(bounds (by omega)).2⟩

/-- A single common policy saving one whole symbol must use a secret of
at least 2n−5 symbols. No assumption about linearity is needed. -/
theorem needed {n K : ℕ} [NeZero n] (hn : 5 ≤ n) (pos : 0 < K)
    (h : ThreeGroups.Common n (2 - 1 / (K:ℝ))) : 2*n - 5 ≤ K := by
  have a : (5:ℝ) ≤ n := by exact_mod_cast hn
  have b := ThreeGroups.barrier hn h
  rw [div_le_div_iff₀ (by positivity) (by linarith)] at b
  have z : 8*n ≤ 4*K + 23 := by exact_mod_cast
    (show 8*(n:ℝ) ≤ 4*K + 23 by linarith)
  omega

theorem benefit_sharp {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    0 ≤ informedSaving n - universalSaving n ∧
    informedSaving n - universalSaving n ≤ 2 / ((2*(n:ℝ)-4)*(2*n-6)) := by
  obtain ⟨low,mid,up⟩ := bounds hn
  have a : (4:ℝ) ≤ n := by exact_mod_cast hn
  have a1 : 0 < 2*(n:ℝ)-4 := by linarith
  have a2 : 0 < 2*(n:ℝ)-6 := by linarith
  refine ⟨sub_nonneg.mpr mid,(sub_le_sub up low).trans ?_⟩
  field_simp
  linarith

end
end OnlineSharing
