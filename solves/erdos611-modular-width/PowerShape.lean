import Mathlib

namespace CoverPowers

structure Parameters (n p a : ℝ) : Prop where
  order : 2 ≤ n
  pos : 0 < p
  small : p ≤ 1
  half : n * (1/2:ℝ)^p = n-1
  cut : 0 < a
  budget : n*a ≤ 1
  space : (2*n-3)*a ≤ 1
  left : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → (n-1)*(z*(1-z^p)) ≤ (1-a)*a^p

/-- Concavity on an interval with the common denominator removed. -/
theorem interpolate {a x b : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (ha : 0 ≤ a) (hl : a ≤ x) (hr : x ≤ b) :
    (b-x)*f a + (x-a)*f b ≤ (b-a)*f x := by
  obtain he | he := (hl.trans hr).eq_or_lt
  · subst b
    have := le_antisymm hr hl
    subst x
    simp
  have h : 0 < b-a := sub_pos.mpr he
  have hm := hf.2 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show b ∈ Set.Ici (0:ℝ) from ha.trans (hl.trans hr))
    (div_nonneg (sub_nonneg.mpr hr) h.le) (div_nonneg (sub_nonneg.mpr hl) h.le)
    (show (b-x)/(b-a)+(x-a)/(b-a)=1 by field_simp; ring)
  simp only [smul_eq_mul] at hm
  rw [show (b-x)/(b-a)*a+(x-a)/(b-a)*b=x by field_simp; ring] at hm
  field_simp at hm
  linarith

variable {n p a : ℝ}

theorem Parameters.diagonal (h : Parameters n p a) {z : ℝ}
    (hz : 0 < z) (hh : z ≤ 1/2) :
    (n-1)*(z*(1-z^p)) ≤ (1-z)*z^p := by
  have hx := interpolate (Real.concaveOn_rpow (sub_nonneg.mpr h.small)
    (sub_le_self _ h.pos.le)) hz.le hh (by norm_num : (1:ℝ)/2 ≤ 1)
  simp only [Real.one_rpow] at hx
  have e : (n-1)*(1/2:ℝ)^(1-p) = n/2 := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<1/2),Real.rpow_one,← mul_div_assoc]
    apply (div_eq_iff (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/2) p).ne').mpr
    linarith [h.half]
  have hw : (n-1)*z^(1-p) ≤ 1+(n-2)*z := by
    have hx' := mul_le_mul_of_nonneg_left hx (show 0 ≤ n-1 by linarith [h.order])
    linarith only [hx',e,congrArg (fun u => z*u) e]
  rw [Real.rpow_sub hz, Real.rpow_one,← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hz p)] at hw
  linarith

theorem Parameters.right (h : Parameters n p a) {z : ℝ}
    (hl : 1/2 ≤ z) (hr : z ≤ 1) :
    (n-1)*(z*(1-z^p)) ≤ (1-1/2)*(1/2:ℝ)^p := by
  have hx := interpolate (Real.concaveOn_rpow h.pos.le h.small)
    (by norm_num : (0:ℝ) ≤ 1/2) hl hr
  rw [Real.one_rpow] at hx
  have hn : 0 < n := by linarith [h.order]
  have hx' := mul_le_mul_of_nonneg_left hx hn.le
  have he : n*(1-z^p) ≤ 2*(1-z) := by
    linarith only [hx',h.half,congrArg (fun u => z*u) h.half]
  have hz' : n*(z*(1-z^p)) ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ z by linarith),sq_nonneg (z-1/2)]
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left hz' (show 0 ≤ n-1 by linarith [h.order]),h.half]

theorem Parameters.between (h : Parameters n p a) {x z : ℝ}
    (hl : a ≤ x) (hr : x ≤ 1/2) (hxz : x ≤ z) (hz : z ≤ 1) :
    (n-1)*(z*(1-z^p)) ≤ (1-x)*x^p := by
  let b := min z (1/2)
  have ha := h.cut
  have hb : x ≤ b := le_min hxz hr
  have ht : (n-1)*(z*(1-z^p)) ≤ (1-b)*b^p := by
    rcases le_total z (1/2) with hh|hh
    · rw [show b = z from min_eq_left hh]
      exact h.diagonal ((ha.trans_le hl).trans_le hxz) hh
    · rw [show b = 1/2 from min_eq_right hh]
      exact h.right hh hz
  have hs := h.left z (ha.le.trans (hl.trans hxz)) hz
  obtain he | he := (hl.trans hb).eq_or_lt
  · rwa [le_antisymm (hb.trans he.ge) hl]
  have hg : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ => t^p - t^(1+p)) :=
    (Real.concaveOn_rpow h.pos.le h.small).sub (convexOn_rpow (le_add_of_nonneg_right h.pos.le))
  have hi := interpolate hg ha.le hl hb
  have hu : (1:ℝ)+p ≠ 0 := by linarith [h.pos]
  rw [Real.rpow_one_add' ha.le hu, Real.rpow_one_add' (ha.trans_le (hl.trans hb)).le hu,
    Real.rpow_one_add' (ha.trans_le hl).le hu] at hi
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [hi,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hb)]

end CoverPowers
#print axioms CoverPowers.Parameters.between
