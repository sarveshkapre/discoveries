module

public import CompositionRatios

@[expose] public section

namespace CompositionRatios

open Filter PowerSeries
open scoped Topology

theorem ratio_a251581 {A : Series} (h0 : constantCoeff A = 1)
    (hA : (1-X)*A=A.subst (steps 1 2)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop (𝓝 2) := by
  have h := ratio_limit (r := 1/2) (α := 1) (β := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 hA
  norm_num at h ⊢
  exact h

theorem ratio_a251572 {A : Series} (h0 : constantCoeff A = 1)
    (hA : (1-X)*A=A.subst (steps 1 1)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop
      (𝓝 ((Real.sqrt 5+1)/2)) := by
  let s := Real.sqrt 5
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by
    by_contra! h
    have := pow_le_pow_left₀ hs0 h 2
    linarith
  have hs3 : s < 3 := by
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num : 0 ≤ (3:ℝ)) h 2
    linarith
  let r := (s-1)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hlt : r < 1 := by dsimp [r]; linarith
  have hsum : 1*r+1*r^2=1 := by dsimp [r]; nlinarith
  have hprod : r*((s+1)/2)=1 := by dsimp [r]; nlinarith
  have hinv : r⁻¹ = (s+1)/2 := by
    have h := congrArg (fun x : ℝ => r⁻¹*x) hprod
    change r⁻¹*(r*((s+1)/2)) = r⁻¹*1 at h
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, mul_one] at h
    exact h.symm
  have h := ratio_limit hr hlt (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) hsum h0 hA
  rwa [hinv] at h

theorem ratio_a251582 {A : Series} (h0 : constantCoeff A = 1)
    (hA : (1-X)*A=A.subst (steps 2 1)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop (𝓝 (Real.sqrt 2+1)) := by
  let s := Real.sqrt 2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by
    by_contra! h
    have := pow_le_pow_left₀ hs0 h 2
    linarith
  have hlt2 : s < 2 := by
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) h 2
    linarith
  let r := s-1
  have hr : 0 < r := by dsimp [r]; linarith
  have hlt : r < 1 := by dsimp [r]; linarith
  have hsum : 2*r+1*r^2=1 := by dsimp [r]; nlinarith
  have hprod : r*(s+1)=1 := by dsimp [r]; nlinarith
  have hinv : r⁻¹ = s+1 := by
    have h := congrArg (fun x : ℝ => r⁻¹*x) hprod
    change r⁻¹*(r*(s+1)) = r⁻¹*1 at h
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, mul_one] at h
    exact h.symm
  have h := ratio_limit hr hlt (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<1) hsum h0 hA
  rwa [hinv] at h

#print axioms ratio_a251572
#print axioms ratio_a251581
#print axioms ratio_a251582

end CompositionRatios
