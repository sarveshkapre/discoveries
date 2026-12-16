import PowerShape

namespace CoverPowers

variable {n p a m k x z : ℝ}

theorem Parameters.early (h : Parameters n p a)
    (hs : m+k=n) (hk : k=0 ∨ 1 ≤ k) (hm : 2 ≤ m)
    (ha : a ≤ x) (hx : x ≤ z) (hz : z ≤ 1) :
    (m-1)*(z*(1-z^p)) ≤ max x (1-k*a-x)*x^p := by
  let t := min x ((1-k*a)/2)
  have ha₀ := h.cut
  have hk₀ : 0 ≤ k := by rcases hk with e|e <;> linarith
  have ha' : a ≤ t := by
    apply le_min ha
    linarith only [h.budget,mul_le_mul_of_nonneg_right hm ha₀.le,congrArg (· * a) hs]
  have hx' : t ≤ x := min_le_left ..
  have hr : t ≤ (1-k*a)/2 := min_le_right ..
  have hu : t ≤ 1/2 := by linarith [mul_nonneg hk₀ ha₀.le]
  have hv : (m-1)*(1-t) ≤ (n-1)*(1-k*a-t) := by
    rcases hk with he|he
    · subst k
      rw [add_zero] at hs
      rw [hs,zero_mul,sub_zero]
    have hd : (n-1)*a ≤ 1-t := by
      linarith only [h.space,hr,mul_le_mul_of_nonneg_right he ha₀.le]
    rw [← hs] at hd ⊢
    linarith only [mul_le_mul_of_nonneg_left hd hk₀]
  have h₁ : (m-1)*(z*(1-z^p)) ≤ (1-k*a-t)*t^p := by
    apply le_of_mul_le_mul_left _ (show 0 < n-1 by linarith [h.order])
    have h₂ := h.between ha' hu (hx'.trans hx) hz
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ m-1 by linarith),
      mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg (ha₀.le.trans ha') p)]
  have h₃ : 1-k*a-t ≤ max x (1-k*a-x) := by
    rcases le_total x ((1-k*a)/2) with he|he
    · rw [show t=x from min_eq_left he]
      exact le_max_right ..
    · rw [show t=(1-k*a)/2 from min_eq_right he]
      exact le_trans (by linarith only [he]) (le_max_left x _)
  exact h₁.trans (mul_le_mul h₃ (Real.rpow_le_rpow (ha₀.le.trans ha') hx' h.pos.le)
    (Real.rpow_nonneg (ha₀.le.trans ha') p) ((ha₀.le.trans ha).trans (le_max_left _ _)))

theorem Parameters.late (h : Parameters n p a)
    (hs : m+k=n) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hx : 0 ≤ x) (ha : x ≤ a) (hz : 1-k*x ≤ z) :
    m*(1-z^p) ≤ x^p := by
  have ha₀ := h.cut
  have hk₀ : 0 < k := by linarith
  have hm₀ : 0 < m := by linarith
  have hu : 0 < 1-k*a := by
    linarith only [h.budget,mul_pos hm₀ ha₀,congrArg (· * a) hs]
  have hv : m*(1-a) ≤ (n-1)*(1-k*a) := by
    rw [show m=n-k by linarith only [hs]]
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h.budget)]
  have hw := h.left (1-k*a) hu.le (by linarith [mul_pos hk₀ ha₀])
  have ht : m*(1-(1-k*a)^p) ≤ a^p := by
    apply le_of_mul_le_mul_left _ (mul_pos (show 0 < n-1 by linarith [h.order]) hu)
    linarith only [mul_le_mul_of_nonneg_left hw hm₀.le, mul_le_mul_of_nonneg_right hv
      (Real.rpow_nonneg ha₀.le p)]
  have hle : 1-k*a ≤ 1-k*x := by linarith [mul_le_mul_of_nonneg_left ha hk₀.le]
  have hg : 1-k*x ≤ 1 := sub_le_self _ (mul_nonneg hk₀.le hx)
  have hc := Real.concaveOn_rpow h.pos.le h.small
  have h₁ := interpolate hc hu.le hle hg
  rw [Real.one_rpow] at h₁
  have h₂ : a*(1-(1-k*x)^p) ≤ x*(1-(1-k*a)^p) := by
    apply le_of_mul_le_mul_left _ hk₀
    linarith only [h₁]
  have h₃ := interpolate hc (le_refl 0) hx ha
  rw [Real.zero_rpow h.pos.ne'] at h₃
  have h₄ := Real.rpow_le_rpow (hu.le.trans hle) hz h.pos.le
  apply le_of_mul_le_mul_left _ ha₀
  linarith only [mul_le_mul_of_nonneg_left h₂ hm₀.le,mul_le_mul_of_nonneg_left ht hx,
    h₃,mul_le_mul_of_nonneg_left h₄ (mul_pos ha₀ hm₀).le]

end CoverPowers
#print axioms CoverPowers.Parameters.early
#print axioms CoverPowers.Parameters.late
