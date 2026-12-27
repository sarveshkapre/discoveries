import Variation.Mixed

/-!
# The mixed moment growth law

Use the same pair of independent trees for both random variables.
The proof includes ratios and arbitrary real powers, with no
restriction on p+q.
-/

noncomputable section
namespace Variation
open Real Filter
open scoped Topology

private theorem choose_radius {a : ℝ} (ha : 0 < a) (p q : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ*(|p|+|q|) < a := by
  have u := div_pos ha (by positivity : 0 < |p|+|q|+1)
  obtain ⟨δ,r,h⟩ := exists_between u
  rw [lt_div_iff₀ (by positivity)] at h
  exact ⟨δ,r,by linarith⟩

theorem mixed_floor {p q x : ℝ} (hx : x < γ*(p+q)) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^x ≤ mixed p q n := by
  obtain ⟨δ,d,h⟩ := choose_radius (sub_pos.mpr hx) p q
  have b : γ-δ < γ := by linarith
  have g : γ < γ+δ := by linarith
  have z := (interval_likely b g).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))
  have w : x < γ*(p+q)-δ*(|p|+|q|) := by linarith only [h]
  filter_upwards [z,grow_power w (by norm_num : (0:ℝ)<1/2),eventually_gt_atTop 0] with n a c pn
  apply c.trans
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left a.le (by positivity)).trans (mixed_lower p q δ pn)

theorem mixed_ceiling {p q x : ℝ} (hx : γ*(p+q) < x) :
    ∀ᶠ n : ℕ in atTop, mixed p q n ≤ (n:ℝ)^x := by
  obtain ⟨δ,d,h⟩ := choose_radius (sub_pos.mpr hx) p q
  have b : γ-δ < γ := by linarith
  have g : γ < γ+δ := by linarith
  let a := γ*(p+q)+δ*(|p|+|q|)
  have w : a < x := by unfold a; linarith only [h]
  let L := |p|+|q|-a
  filter_upwards [rapid_window b g L,absorb w (by norm_num : (0:ℝ)<2),
    eventually_gt_atTop 0] with n e c pn
  have z := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (n:ℝ)^(|p|+|q|))
  rw [← rpow_add (by positivity),show |p|+|q| + -L = a by unfold L; ring] at z
  exact (mixed_upper p q δ pn).trans ((add_le_add le_rfl z).trans ((two_mul _).ge.trans c))

/-- The expectation is of a product on a single pair of trees.
For example p = −1 and q = 1 give the mean gain ratio. -/
theorem mixed_moments (p q : ℝ) :
    Tendsto (fun n : ℕ => log (mixed p q n) / log n) atTop (𝓝 (γ*(p+q))) := by
  have pos {n : ℕ} (hn : 1 < n) : 1 < (n:ℝ) := by exact_mod_cast hn
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨v,u,h⟩ := exists_between hx
    filter_upwards [mixed_floor h,eventually_gt_atTop 1] with n a hn
    have c := log_pos (pos hn)
    rw [lt_div_iff₀ c]
    have w := log_le_log (by positivity) a
    rw [log_rpow (by positivity)] at w
    exact (mul_lt_mul_of_pos_right u c).trans_le w
  intro x hx
  obtain ⟨v,u,h⟩ := exists_between hx
  have low := mixed_floor (show γ*(p+q)-1 < γ*(p+q) by linarith)
  filter_upwards [mixed_ceiling u,low,eventually_gt_atTop 1] with n a l hn
  have c := log_pos (pos hn)
  rw [div_lt_iff₀ c]
  have w := log_le_log (lt_of_lt_of_le (by positivity) l) a
  rw [log_rpow (by positivity)] at w
  exact w.trans_lt (mul_lt_mul_of_pos_right h c)

end Variation
