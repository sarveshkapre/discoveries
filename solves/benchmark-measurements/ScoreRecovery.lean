import Mathlib.Tactic

/-! Amplification by signed inverse columns, and the unique-outcome test. -/
namespace Stopped
open Finset
noncomputable section
variable {I S : Type} [Fintype I] [Fintype S]

theorem mixtures (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1)
    (v : I → S → ℝ) (d : ℝ)
    (bound : ∀ i j, ∑ s, |v i s - v j s| ≤ d) :
    ∑ s, |(∑ i, x i * v i s) - ∑ j, y j * v j s| ≤ d := by
  have eqn (s : S) : (∑ i, x i * v i s) - ∑ j, y j * v j s =
      ∑ i, ∑ j, x i * y j * (v i s - v j s) := by
    simp_rw [mul_sub,sum_sub_distrib]
    congr 1
    · apply sum_congr rfl
      intro i _
      rw [← sum_mul,← mul_sum,sy,mul_one]
    · rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_mul,← sum_mul,sx,one_mul]
  calc
    _ ≤ ∑ s, ∑ i, ∑ j, x i * y j * |v i s - v j s| := by
      apply sum_le_sum
      intro s _
      rw [eqn]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
      rw [abs_mul,abs_of_nonneg (mul_nonneg (hx i) (hy j))]
    _ ≤ ∑ i, ∑ j, x i * y j * d := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (bound i j) (mul_nonneg (hx i) (hy j))
    _ = d := by simp_rw [← sum_mul,← mul_sum,sy,mul_one,sx,one_mul]

theorem inverse_diameter (a b : I → ℝ) (v : I → S → ℝ) (C r : ℝ) (hr : 0 ≤ r)
    (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1)
    (split : ∀ i, a i - b i = r * (x i-y i))
    (bound : ∀ i j, ∑ s, |v i s - v j s| ≤ 2*C) :
    (∑ s, |∑ i, (a i - b i)*v i s|) / 2 ≤ C*r := by
  have h := mixtures x y hx hy sx sy v (2*C) bound
  have f (s : S) : |∑ i, (a i-b i)*v i s| =
      r * |(∑ i, x i * v i s) - ∑ i, y i * v i s| := by
    simp_rw [split,mul_assoc,sub_mul,← mul_sum,sum_sub_distrib,abs_mul,abs_of_nonneg hr]
  simp_rw [f,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h hr]

theorem audit_bound (C r f t : ℝ) (hc : 1 ≤ C) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : f ≤ C*t) :
    f ≤ (r*f + (1-r)*t)/(r+(1-r)/C) := by
  have cp : 0 < C := by linarith
  have dp : 0 < r+(1-r)/C := by
    rcases hr.eq_or_lt with hh|hh
    · subst r
      simp [cp]
    · exact add_pos_of_pos_of_nonneg hh (div_nonneg (by linarith) cp.le)
  rw [le_div_iff₀ dp]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hf)]

omit [Fintype I] in
theorem product_overlap (p q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ i, p i = 0 ∨ q i ≤ p i) (m : ℕ) (word : Fin m → I) :
    min (∏ l, p (word l)) (∏ l, q (word l)) = ∏ l, min (p (word l)) (q (word l)) := by
  by_cases hz : ∃ l, p (word l) = 0
  · obtain ⟨l,e⟩ := hz
    have z : min (p (word l)) (q (word l)) = 0 := by rw [e,min_eq_left (hq _)]
    rw [prod_eq_zero (mem_univ l) e,prod_eq_zero (f := fun j => min (p (word j)) (q (word j))) (mem_univ l) z]
    exact min_eq_left (prod_nonneg fun _ _ => hq _)
  · have le (l : Fin m) : q (word l) ≤ p (word l) :=
      (h (word l)).resolve_left fun e => hz ⟨l,e⟩
    have hprod : ∏ l, q (word l) ≤ ∏ l, p (word l) :=
      Finset.prod_le_prod₀ (fun _ _ => hq _) (fun l _ => le l)
    rw [min_eq_right hprod]
    exact prod_congr rfl fun l _ => (min_eq_right (le l)).symm

end
end Stopped
#print axioms Stopped.mixtures
#print axioms Stopped.inverse_diameter
#print axioms Stopped.audit_bound
#print axioms Stopped.product_overlap
