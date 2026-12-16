import Mathlib.Tactic

/-! The two Cauchy--Schwarz steps with arbitrary deterministic tuple weights.
The first index of q is the tuple of all coordinates except the one removed.
No symmetry is imposed on those weights. -/
namespace RareLabel
open Finset
noncomputable section
variable {Ω Y T : Type} [Fintype Ω] [Fintype Y] [Fintype T]

theorem weighted_cs (p F G : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ x, p x * F x * G x)^2 ≤ (∑ x, p x * F x^2) * (∑ x, p x * G x^2) := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun x => Real.sqrt (p x) * F x) (fun x => Real.sqrt (p x) * G x)
  have a (x : Ω) : Real.sqrt (p x) * F x * (Real.sqrt (p x) * G x) = p x * F x * G x := by
    calc
      _ = (Real.sqrt (p x))^2 * F x * G x := by ring
      _ = _ := by rw [Real.sq_sqrt (hp x)]
  simpa only [a,mul_pow,Real.sq_sqrt (hp _)] using H

theorem covariance_form [DecidableEq Y] (p : Ω → ℝ) (X : Ω → Y → ℝ)
    (v : Y → ℝ) (m : ℝ)
    (hcov : ∀ i j, ∑ x, p x * X x i * X x j = (if i=j then 1 else 0) - m) :
    (∑ x, p x * (∑ i, v i * X x i)^2) =
      (∑ i, (v i)^2) - m * (∑ i, v i)^2 := by
  have h (x : Ω) : p x * (∑ i, v i * X x i)^2 =
      ∑ i, ∑ j, v i * v j * (p x * X x i * X x j) := by
    rw [pow_two,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [h]
  rw [sum_comm]
  simp_rw [show ∀ i, (∑ x, ∑ j, v i * v j * (p x * X x i * X x j)) =
    (∑ j, ∑ x, v i * v j * (p x * X x i * X x j)) from fun _ => sum_comm]
  simp_rw [← mul_sum,hcov,mul_sub,sum_sub_distrib]
  congr 1
  · simp [mul_ite,pow_two]
  · rw [pow_two,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by ring

theorem tuple_removal [DecidableEq Y] (p : Ω → ℝ) (X : Ω → Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (m : ℝ) (hm : 0 ≤ m)
    (hcov : ∀ i j, ∑ x, p x * X x i * X x j = (if i=j then 1 else 0) - m)
    (q : T → Y → ℝ) (V : T → Ω → ℝ) (cap energy : ℝ)
    (hq : ∀ t i, |q t i| ≤ cap)
    (hv : (∑ t, ∑ x, p x * (V t x)^2) ≤ energy) :
    (∑ t, ∑ x, p x * (∑ i, q t i * X x i) * V t x)^2 ≤
      (Fintype.card T : ℝ) * ((Fintype.card Y : ℝ) * cap^2) * energy := by
  let R := (Fintype.card Y : ℝ) * cap^2
  let C (t : T) := ∑ x, p x * (∑ i, q t i * X x i) * V t x
  have ht (t : T) : (C t)^2 ≤ R * ∑ x, p x * (V t x)^2 := by
    refine le_trans (weighted_cs p (fun x => ∑ i, q t i * X x i) (V t) hp) ?_
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _))
    rw [covariance_form p X (q t) m hcov]
    refine le_trans (sub_le_self _ (mul_nonneg hm (sq_nonneg _))) ?_
    calc
      _ ≤ ∑ _i : Y, cap^2 := by
        apply sum_le_sum
        intro i _
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hq t i) 2
      _ = R := by simp [R]
  have hs : ∑ t, (C t)^2 ≤ R * energy := by
    refine le_trans (sum_le_sum fun t _ => ht t) ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left hv
    unfold R
    positivity
  have hfinal : (∑ t, C t)^2 ≤ (Fintype.card T : ℝ) * ∑ t, (C t)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : T => (1:ℝ)) C
  exact hfinal.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by positivity))

theorem product_energy (a : Y → ℝ) (K M : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hk : ∀ i, a i ≤ K) (hK : 0 ≤ K) (hs : ∑ i, a i ≤ M) :
    ∑ i, a i^2 ≤ K * M := by
  calc
    _ ≤ ∑ i, K * a i := sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hk i) (ha i)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs hK

end
end RareLabel
#print axioms RareLabel.weighted_cs
#print axioms RareLabel.covariance_form
#print axioms RareLabel.tuple_removal
#print axioms RareLabel.product_energy
