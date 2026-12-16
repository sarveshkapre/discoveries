import AnalyticCore

/-! A depth-dependent charge for an adaptive prefix of the search tree.
    The query model, the conditional product step, and the final batch
    argument are given in the accompanying paper. -/

open Finset

namespace MerkleROM

noncomputable def debit (h c : ℝ) : ℝ :=
  h - 1 - Real.log h + max 0 (phi c + c * Real.log h)

theorem debit_nonneg {h c : ℝ} (hh : 0 < h) : 0 ≤ debit h c :=
  add_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hh)) (le_max_left _ _)

theorem debit_one {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) : debit 1 c = phi c := by
  simp [debit, max_eq_right (phi_nonneg hc hc')]

theorem debit_uniform {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    debit (Real.exp (-1)) c = Real.exp (-1) := by
  unfold debit
  rw [Real.log_exp, max_eq_left (by linarith [phi_le_self hc hc'] : phi c + c * -1 ≤ 0)]
  ring

theorem priced_edge {h r c : ℝ} (hr : 0 < r) (hh : 0 < h) (hh' : h ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    Real.log r - c * Real.log (min 1 r) ≤ h * (r - 1) + debit h c := by
  unfold debit
  have hm := Real.log_mul hh.ne' hr.ne'
  by_cases hr' : r ≤ 1
  · have hp : h*r ≤ 1 := mul_le_one₀ hh' hr.le hr'
    have ht := sharp_log_coupling (mul_pos hh hr) hc hc'
    rw [min_eq_right hp,hm] at ht
    rw [min_eq_right hr']
    linarith only [ht, le_max_right (0:ℝ) (phi c + c * Real.log h)]
  · rw [min_eq_left (le_of_not_ge hr'),Real.log_one,mul_zero,sub_zero]
    have ht := Real.log_le_sub_one_of_pos (mul_pos hh hr)
    rw [hm] at ht
    linarith only [ht, le_max_left (0:ℝ) (phi c + c * Real.log h)]

theorem priced_path {I : Type*} [Fintype I] (r c : I → ℝ) (h : ℝ)
    (hh : 0 < h) (hh' : h ≤ 1)
    (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, c i ≤ 1) :
    (∑ i, Real.log (r i)) - (∑ i, c i * Real.log (min 1 (r i))) ≤
      h * (∑ i, (r i - 1)) + ∑ i, debit h (c i) := by
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => priced_edge (hr i) hh hh' (hc i) (hc' i)

theorem prefix_bound {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (p : Ω → ℝ) (w η : J → ℝ) (b : Ω → J → ℝ) (r c : Ω → I → ℝ)
    (D C h : ℝ) (hh : 0 < h) (hh' : h ≤ 1)
    (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (hw : ∀ j, 0 ≤ w j) (hη : ∀ j, 0 < η j)
    (hb : ∀ z j, 0 < b z j) (hmean : ∀ j, ∑ z, p z * b z j ≤ η j)
    (hr : ∀ z i, 0 < r z i) (hc : ∀ z i, 0 ≤ c z i) (hc' : ∀ z i, c z i ≤ 1)
    (hdrift : ∑ z, p z * (∑ i, (r z i - 1)) ≤ 0)
    (hcost : ∀ z, ∑ i, debit h (c z i) ≤ C)
    (hpath : ∀ z, D - (∑ j, w j * Real.log (b z j)) ≤
       (∑ i, Real.log (r z i)) - ∑ i, c z i * Real.log (min 1 (r z i))) :
    D ≤ C + ∑ j, w j * Real.log (η j) := by
  apply fractional_log_bound p w η b (fun z => h * (∑ i, (r z i - 1))) D C
    hp hnorm hw hη hb hmean
  · have haux := mul_nonpos_of_nonneg_of_nonpos hh.le hdrift
    rw [mul_sum] at haux
    simpa only [mul_left_comm, mul_assoc, mul_comm] using haux
  · intro z
    have hl := (hpath z).trans (priced_path _ _ h hh hh' (hr z) (hc z) (hc' z))
    linarith only [hl, hcost z]

#print axioms debit_uniform
#print axioms debit_one
#print axioms priced_edge
#print axioms priced_path
#print axioms prefix_bound

end MerkleROM
