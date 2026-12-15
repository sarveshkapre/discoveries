/- The common-root result is due to maxkieff.
This file passes from the three-arm moment calculation to arbitrary
polynomial multiplicity. A vanishing input may be identically zero. -/
import CommonMoments
import Mathlib.Analysis.Real.Sqrt
open Polynomial PEqualNP.Outside.L_gct_234.SparseCubes
namespace BinomialOrder
noncomputable section

private def test (n : ℕ) (m v : ℝ) :=
  let h := Real.sqrt v
  cubeFour 1 (-1) (m/3+h) (m/3-h) n / (2*h)^3

private theorem scaled (x y t : ℝ) (n : ℕ) :
    cubeFour t (-t) x y n =
      (t*(x-y))^3 * test n (3*(x+y)/2) ((x-y)^2/4) := by
  have ea : (x-y)^2/4 = ((x-y)/2)^2 := by ring
  rw [ea]
  unfold test
  dsimp only
  rw [Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_of_neg (by linarith : (x-y)/2 < 0)]
    rw [show 3*(x+y)/2/3 + -((x-y)/2) = y by ring,
        show 3*(x+y)/2/3 - -((x-y)/2) = x by ring]
    have hb : 2 * -((x-y)/2) ≠ 0 := by linarith
    rw [← mul_div_assoc, eq_div_iff (pow_ne_zero 3 hb)]
    simp only [cubeFour, show 2*y+x=x+2*y by ring, show y+2*x=2*x+y by ring]
    ring
  · subst y
    simp only [cubeFour, sub_self, mul_zero, zero_pow (by decide : (3:ℕ)≠0),zero_mul,
      show 2*x+x=3*x by ring, show x+2*x=3*x by ring]
    ring
  · rw [abs_of_pos (by linarith : 0 < (x-y)/2)]
    rw [show 3*(x+y)/2/3+(x-y)/2=x by ring,show 3*(x+y)/2/3-(x-y)/2=y by ring]
    have hb : 2 * ((x-y)/2) ≠ 0 := by linarith
    rw [← mul_div_assoc,eq_div_iff (pow_ne_zero 3 hb)]
    unfold cubeFour
    ring

theorem vanishing_all_degrees (a : Arm) (r : ℝ) (h : a.value r=0) (n : ℕ) :
    moment (3*0) r n (a.poly^3) =
    a.vanWeight r * test n a.vanMean a.vanVariance := by
  have e : a.rightMass r = -a.leftMass r := by unfold Arm.value at h; linarith
  rw [moment_arm_cube, e, sub_zero,sub_zero]
  exact scaled _ _ _ _

private def obs (a : Arm) (n : ℕ) (t : ℝ) :=
  uniformCubeMoment n (a.vanMean-t) a.vanVariance

private theorem two (a b : Arm) (u v : ℝ)
    (H : ∀ n : ℕ, n ≤ 4 → ∀ t : ℝ, u*obs a n t+v*obs b n t=0)
    (F : ℝ → ℝ → ℝ) :
    u*F a.vanMean a.vanVariance + v*F b.vanMean b.vanVariance = 0 := by
  have h0 := H 0 (by decide) 0
  have h1 := H 1 (by decide) 0
  have h2 := H 2 (by decide) 0
  norm_num [obs,uniformCubeMoment] at h0 h1 h2
  have hv : v = -u := by linarith
  subst v
  by_cases hu : u=0
  · simp [hu]
  have he : a.vanMean=b.vanMean := by
    apply mul_left_cancel₀ hu
    linear_combination h1
  rw [he] at h2
  have ev : a.vanVariance=b.vanVariance := by
    apply mul_left_cancel₀ hu
    linear_combination h2
  rw [he,ev]
  ring

private theorem three (a b c : Arm) (u v w : ℝ)
    (H : ∀ n : ℕ, n ≤ 4 → ∀ t : ℝ, u*obs a n t+v*obs b n t+w*obs c n t=0)
    (F : ℝ → ℝ → ℝ) :
    u*F a.vanMean a.vanVariance + v*F b.vanMean b.vanVariance +
    w*F c.vanMean c.vanVariance = 0 := by
  by_cases hu : u=0
  · simp only [hu, zero_mul, zero_add] at H ⊢
    exact two _ _ _ _ H F
  by_cases hv : v=0
  · simp only [hv, zero_mul, add_zero] at H ⊢
    exact two _ _ _ _ H F
  by_cases hw : w=0
  · simp only [hw, zero_mul, add_zero] at H ⊢
    exact two _ _ _ _ H F
  have h0 := H 0 (by decide) 0
  norm_num [obs,uniformCubeMoment] at h0
  let p := -u/w
  have q : 1-p = -v/w := by dsimp [p];field_simp;linear_combination h0
  obtain ⟨ea,eb,va,vb⟩ := common_mixture p a b c
    (div_ne_zero (neg_ne_zero.mpr hu) hw)
    (by rw [q];exact div_ne_zero (neg_ne_zero.mpr hv) hw)
    (by
      intro n hn
      rw [q]
      have e := H n hn c.vanMean
      dsimp [obs] at e
      rw [sub_self] at e
      dsimp [p]
      field_simp
      linear_combination -e)
  rw [ea,eb,va,vb]
  linear_combination F c.vanMean c.vanVariance * h0

theorem maxkieff_common (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r : ℝ)
    (hr : r ≠ 0) (hP : total s g ≠ 0) (hz : ∀ i, (g i).value r = 0) :
    (total s g).rootMultiplicity r ≤ 7 := by
  by_contra! large
  let u (i : Fin 3) := s i*(g i).vanWeight r
  have H (n : ℕ) (hn : n ≤ 4) (t : ℝ) :
      u 0 * obs (g 0) n t + u 1 * obs (g 1) n t + u 2 * obs (g 2) n t = 0 := by
    have e := moment_eq_zero_of_lt_rootMultiplicity (3*(t/3)) r (total s g)
      (show n+3 < _ by omega)
    simp only [total,moment_add,Fin.sum_univ_three,moment_C_mul] at e
    rw [arm_vanMoment _ _ _ (hz 0) n (by omega),
        arm_vanMoment _ _ _ (hz 1) n (by omega),
        arm_vanMoment _ _ _ (hz 2) n (by omega)] at e
    rw [show 3*(t/3)=t by ring] at e
    apply mul_left_cancel₀ (show ((n:ℝ)+1)*(n+2)*(n+3) ≠ 0 by positivity)
    dsimp [u,obs]
    linear_combination e
  apply hP
  apply eq_zero_of_moments (3*0) r hr
  intro n _
  simp only [total,moment_add, Fin.sum_univ_three,moment_C_mul]
  rw [vanishing_all_degrees _ _ (hz 0),vanishing_all_degrees _ _ (hz 1),
      vanishing_all_degrees _ _ (hz 2)]
  simpa only [u,mul_assoc] using three _ _ _ _ _ _ H (test n)

#print axioms maxkieff_common
end
end BinomialOrder
