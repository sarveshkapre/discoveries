import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Analytic core for a fractional disjoint product argument

This file formalizes the real-variable and finite-expectation part of the
argument. It does NOT formalize random-oracle algorithms, the tilted transcript
construction, or the maximal coupling. Those bridges are proved in the
accompanying research note and appear here as explicit hypotheses.

The checked declarations are listed in AxiomAudit.
-/

open scoped BigOperators
open Finset

namespace MerkleROM

noncomputable def phi (c : ℝ) : ℝ := c + (1 - c) * Real.log (1 - c)

theorem phi_nonneg {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 ≤ phi c := by
  by_cases hc : c = 1
  · simp [phi, hc]
  · have hs : 0 < 1 - c := by
      by_contra hh
      apply hc
      linarith
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hs) hs.le
    have he : (1 - c) * (1 - (1 - c)⁻¹) = -c := by
      field_simp
      ring
    rw [he] at h
    dsimp [phi]
    linarith

theorem phi_le_self {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : phi c ≤ c := by
  have hs0 : 0 ≤ 1 - c := by linarith
  have hs1 : 1 - c ≤ 1 := by linarith
  have hl : Real.log (1 - c) ≤ 0 := Real.log_nonpos hs0 hs1
  have hm := mul_nonpos_of_nonneg_of_nonpos hs0 hl
  dsimp [phi]
  linarith

/-- Sharp scalar cost. Equality holds at `r = 1-c` when `c < 1`. -/
theorem sharp_log_coupling {r c : ℝ} (hr : 0 < r)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.log r - c * Real.log (min 1 r) ≤ r - 1 + phi c := by
  by_cases hr1 : r ≤ 1
  · rw [min_eq_right hr1]
    by_cases hc : c = 1
    · simp [hc, phi]
      linarith
    · have hs : 0 < 1 - c := by
        by_contra hh
        apply hc
        linarith
      have hl := Real.log_le_sub_one_of_pos (div_pos hr hs)
      rw [Real.log_div (ne_of_gt hr) (ne_of_gt hs)] at hl
      have hm := mul_le_mul_of_nonneg_left hl hs.le
      have he : (1 - c) * (r / (1 - c) - 1) = r - (1 - c) := by
        field_simp
      rw [he] at hm
      dsimp [phi]
      nlinarith
  · have hr1' : 1 ≤ r := by linarith
    rw [min_eq_left hr1', Real.log_one, mul_zero, sub_zero]
    have hl := Real.log_le_sub_one_of_pos hr
    have hp := phi_nonneg hc0 hc1
    linarith

theorem sharp_log_coupling_equality {c : ℝ} (hc0 : 0 ≤ c) (_hc1 : c < 1) :
    Real.log (1 - c) - c * Real.log (min 1 (1 - c)) =
      (1 - c) - 1 + phi c := by
  rw [min_eq_right (by linarith : 1 - c ≤ 1)]
  dsimp [phi]
  ring

/-- The multiplicative form used in the written proof. -/
theorem sharp_coupling {r c : ℝ} (hr : 0 < r)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    r * Real.exp (1 - r - phi c) ≤ (min 1 r) ^ c := by
  have hm : 0 < min 1 r := lt_min zero_lt_one hr
  apply (Real.log_le_log_iff (mul_pos hr (Real.exp_pos _))
    (Real.rpow_pos_of_pos hm _)).mp
  rw [Real.log_mul (ne_of_gt hr) (ne_of_gt (Real.exp_pos _)),
    Real.log_exp, Real.log_rpow hm]
  linarith [sharp_log_coupling hr hc0 hc1]

/-- Finite Jensen bound with a known upper bound on the arithmetic mean. -/
theorem mean_log_le_log_bound {Ω : Type*} [Fintype Ω]
    (p x : Ω → ℝ) (η : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (hx : ∀ z, 0 < x z) (hη : 0 < η)
    (hmean : ∑ z, p z * x z ≤ η) :
    ∑ z, p z * Real.log (x z) ≤ Real.log η := by
  have hpoint : ∀ z, p z * (Real.log (x z) - Real.log η) ≤
      p z * (x z / η - 1) := by
    intro z
    have h := Real.log_le_sub_one_of_pos (div_pos (hx z) hη)
    rw [Real.log_div (ne_of_gt (hx z)) (ne_of_gt hη)] at h
    exact mul_le_mul_of_nonneg_left h (hp z)
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpoint z)
  have hleft : (∑ z, p z * (Real.log (x z) - Real.log η)) =
      (∑ z, p z * Real.log (x z)) - Real.log η := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm, one_mul]
  have hright : (∑ z, p z * (x z / η - 1)) =
      (∑ z, p z * x z) / η - 1 := by
    simp only [mul_sub, ← mul_div_assoc, mul_one]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hnorm]
  rw [hleft, hright] at hsum
  have hdiv : (∑ z, p z * x z) / η ≤ 1 := (div_le_one hη).mpr hmean
  linarith

/--
The finite analytic implication underlying the fractional product theorem.
The pointwise hypothesis is supplied by the likelihood identity and scalar
coupling inequality. `hdrift` is the conditional likelihood-ratio drift bound.
The operational construction of these quantities is outside this file.
-/
theorem fractional_log_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (p : Ω → ℝ) (w η : J → ℝ) (b : Ω → J → ℝ)
    (drift : Ω → ℝ) (D C : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (hw : ∀ j, 0 ≤ w j) (hη : ∀ j, 0 < η j)
    (hb : ∀ z j, 0 < b z j)
    (hmean : ∀ j, ∑ z, p z * b z j ≤ η j)
    (hdrift : ∑ z, p z * drift z ≤ 0)
    (hpoint : ∀ z, D ≤ C + drift z + ∑ j, w j * Real.log (b z j)) :
    D ≤ C + ∑ j, w j * Real.log (η j) := by
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpoint z) (hp z))
  have he : (∑ z, p z * (C + drift z + ∑ j, w j * Real.log (b z j))) =
      C + (∑ z, p z * drift z) +
        ∑ j, w j * (∑ z, p z * Real.log (b z j)) := by
    simp_rw [mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hnorm, one_mul, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [← Finset.sum_mul, hnorm, one_mul, he] at hsum
  have hj : (∑ j, w j * (∑ z, p z * Real.log (b z j))) ≤
      ∑ j, w j * Real.log (η j) := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left
      (mean_log_le_log_bound p (fun z => b z j) (η j) hp hnorm
        (fun z => hb z j) (hη j) (hmean j)) (hw j)
  linarith

/-- Pointwise logarithmic cost from the likelihood and score identities. -/
theorem transcript_log_bound {I : Type*} [Fintype I]
    (r c : I → ℝ) (D A B C : ℝ)
    (hr : ∀ i, 0 < r i) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1)
    (hlikelihood : D = A + ∑ i, Real.log (r i))
    (hscore : B = A + ∑ i, c i * Real.log (min 1 (r i)))
    (hcost : ∑ i, phi (c i) ≤ C) :
    D ≤ C + (∑ i, (r i - 1)) + B := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    sharp_log_coupling (hr i) (hc0 i) (hc1 i))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  linarith

/--
Full finite transcript analytic theorem. Likelihood telescoping, score locality,
and expected drift are explicit hypotheses, not asserted oracle facts.
-/
theorem finite_transcript_bound {Ω I J : Type*}
    [Fintype Ω] [Fintype I] [Fintype J]
    (p : Ω → ℝ) (w η : J → ℝ) (b : Ω → J → ℝ)
    (r c : Ω → I → ℝ) (A : Ω → ℝ) (D C : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (hw : ∀ j, 0 ≤ w j) (hη : ∀ j, 0 < η j)
    (hb : ∀ z j, 0 < b z j)
    (hmean : ∀ j, ∑ z, p z * b z j ≤ η j)
    (hr : ∀ z i, 0 < r z i)
    (hc0 : ∀ z i, 0 ≤ c z i) (hc1 : ∀ z i, c z i ≤ 1)
    (hlikelihood : ∀ z, D = A z + ∑ i, Real.log (r z i))
    (hscore : ∀ z, (∑ j, w j * Real.log (b z j)) =
      A z + ∑ i, c z i * Real.log (min 1 (r z i)))
    (hcost : ∀ z, ∑ i, phi (c z i) ≤ C)
    (hdrift : ∑ z, p z * (∑ i, (r z i - 1)) ≤ 0) :
    D ≤ C + ∑ j, w j * Real.log (η j) := by
  apply fractional_log_bound p w η b (fun z => ∑ i, (r z i - 1)) D C
    hp hnorm hw hη hb hmean hdrift
  intro z
  exact transcript_log_bound (r z) (c z) D (A z)
    (∑ j, w j * Real.log (b z j)) C
    (hr z) (hc0 z) (hc1 z) (hlikelihood z) (hscore z) (hcost z)

/-- Exponentiating the finite transcript conclusion recovers a product bound. -/
theorem fractional_exp_bound {D C : ℝ} {J : Type*} [Fintype J]
    (w η : J → ℝ) (hη : ∀ j, 0 < η j)
    (hbound : D ≤ C + ∑ j, w j * Real.log (η j)) :
    Real.exp D ≤ Real.exp C * ∏ j, (η j) ^ (w j) := by
  calc
    Real.exp D ≤ Real.exp (C + ∑ j, w j * Real.log (η j)) :=
      Real.exp_le_exp.mpr hbound
    _ = Real.exp C * ∏ j, (η j) ^ (w j) := by
      rw [Real.exp_add, Real.exp_sum]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [Real.rpow_def_of_pos (hη j)]
      congr 1
      ring

/-- The new bound is strictly below one at every nontrivial hardness level. -/
theorem optimized_factor_lt_one {s k : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hk : 0 < k) : Real.exp (k * (Real.log s + 1 - s)) < 1 := by
  have hl := Real.log_lt_sub_one_of_pos hs0 (ne_of_lt hs1)
  have hn : Real.log s + 1 - s < 0 := by linarith
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hk hn)

/-- Algebraic evaluation of the fractional cost at the optimizing weight. -/
theorem optimized_cost_identity (s k : ℝ) :
    k * phi (1 - s) + (1 - s) * (k * Real.log s) =
      k * (Real.log s + 1 - s) := by
  simp only [phi, sub_sub_cancel]
  ring

/-- The proposed weight is a global minimizer, without a calculus argument. -/
theorem optimized_cost_minimizes {s k w : ℝ}
    (hs : 0 < s) (hk : 0 ≤ k) (_hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    k * (Real.log s + 1 - s) ≤ k * phi w + w * (k * Real.log s) := by
  by_cases hw : w = 1
  · subst w
    simp only [phi, sub_self, zero_mul, add_zero, one_mul]
    nlinarith
  · have hu : 0 < 1 - w := by
      by_contra hh
      apply hw
      linarith
    have hl := Real.log_le_sub_one_of_pos (div_pos hs hu)
    rw [Real.log_div (ne_of_gt hs) (ne_of_gt hu)] at hl
    have hm := mul_le_mul_of_nonneg_left hl hu.le
    have he : (1 - w) * (s / (1 - w) - 1) = s - (1 - w) := by
      field_simp
    rw [he] at hm
    have hbase : Real.log s + 1 - s ≤ phi w + w * Real.log s := by
      dsimp [phi]
      nlinarith
    have h := mul_le_mul_of_nonneg_left hbase hk
    nlinarith

end MerkleROM

#print axioms MerkleROM.sharp_coupling
#print axioms MerkleROM.fractional_log_bound
#print axioms MerkleROM.finite_transcript_bound
#print axioms MerkleROM.fractional_exp_bound
#print axioms MerkleROM.optimized_factor_lt_one
#print axioms MerkleROM.optimized_cost_minimizes
