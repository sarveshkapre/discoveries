import EntropyCoverage
import TableLogBounds

/-! Möbius inversion expresses the difference between the integer
profile and the scaled eight-atom profile as a sum of coverage profiles.
All coefficients share the denominator 100000. -/
namespace CsirmazAudit.Counterexample175
open Finset Real

def residual (S : Finset (Fin 5)) (p : ℕ) : ℤ :=
  (if p = 2 then (rawRank S : ℤ) * 100000 else 0) - 5003 * entropyCoeff S p

def correction (A : Finset (Fin 5)) (p : ℕ) : ℤ :=
  ∑ J ∈ A.powerset, (if (A.card - J.card) % 2 = 0 then 1 else -1) *
    (residual univ p - residual (univ \ J) p)

def correctionLower (A : Finset (Fin 5)) : ℤ :=
  ∑ p ∈ logPrimes, correction A p *
    (if 0 ≤ correction A p then logLower p else logUpper p)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem residual_certificate : ∀ S : Finset (Fin 5), ∀ p : logPrimes,
    residual S p = ∑ J ∈ univ.filter (fun J : Finset (Fin 5) ↦ (J ∩ S).Nonempty),
      correction J p := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem positive_certificate : ∀ J : Finset (Fin 5), 0 ≤ correctionLower J := by decide

noncomputable def evaluate (c : ℕ → ℤ) : ℝ :=
  (∑ p ∈ logPrimes, (c p : ℝ) * log (p : ℝ)) / 100000

theorem correction_nonneg (J : Finset (Fin 5)) : 0 ≤ evaluate (correction J) := by
  have lower (p : ℕ) (hp : p ∈ logPrimes) :
      ((correction J p * (if 0 ≤ correction J p then logLower p else logUpper p) : ℤ) : ℝ) /
        1000000 ≤ (correction J p : ℝ) * log (p : ℝ) := by
    have h := table_log_bounds p hp
    rw [Int.cast_mul, mul_div_assoc]
    split
    · rename_i pos
      exact mul_le_mul_of_nonneg_left h.1 (by exact_mod_cast pos)
    · rename_i neg
      exact mul_le_mul_of_nonpos_left h.2 (Int.cast_nonpos.mpr (le_of_not_ge neg))
  have totals := Finset.sum_le_sum lower
  rw [← Finset.sum_div, ← Int.cast_sum] at totals
  have nonneg : 0 ≤ (correctionLower J : ℝ) / 1000000 :=
    div_nonneg (by exact_mod_cast positive_certificate J) (by norm_num)
  exact div_nonneg (nonneg.trans totals) (by norm_num)

private theorem residual_eval (S : Finset (Fin 5)) :
    evaluate (residual S) = log 2 * (rawRank S : ℝ) - (5003/100 : ℝ) * tableLaw.profile S := by
  rw [tableEntropy]
  unfold evaluate
  have expand (p : ℕ) :
      (residual S p : ℝ) * log (p : ℝ) =
        (if p = 2 then (rawRank S : ℝ) * 100000 * log (p : ℝ) else 0) -
          5003 * ((entropyCoeff S p : ℝ) * log (p : ℝ)) := by
    by_cases h : p = 2 <;> simp [residual,h] <;> ring
  simp only [expand, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have single :
      (∑ p ∈ logPrimes, if p = 2 then (rawRank S : ℝ) * 100000 * log (p : ℝ) else 0) =
        (rawRank S : ℝ) * 100000 * log 2 := by
    rw [Finset.sum_eq_single 2]
    · simp
    · intro p _ h
      simp [h]
    · exact fun h ↦ False.elim (h (by decide))
  rw [single]
  ring

private theorem correction_eval (S : Finset (Fin 5)) :
    evaluate (residual S) = ∑ J : Finset (Fin 5), evaluate (correction J) * coverage J S := by
  let C := univ.filter (fun J : Finset (Fin 5) ↦ (J ∩ S).Nonempty)
  have e (p : ℕ) (hp : p ∈ logPrimes) :
      (residual S p : ℝ) = ∑ J ∈ C, (correction J p : ℝ) := by
    exact_mod_cast residual_certificate S (⟨p,hp⟩ : logPrimes)
  conv_rhs =>
    enter [2,J]
    simp only [coverage, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  change evaluate (residual S) = ∑ J ∈ C, evaluate (correction J)
  unfold evaluate
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.sum_comm (s := C)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [e p hp, Finset.sum_mul]

theorem rawRank_entropy : EntropyApproximable (fun S ↦ (rawRank S : ℝ)) := by
  have corrections := EntropyApproximable.sum (univ : Finset (Finset (Fin 5)))
    (fun J S ↦ evaluate (correction J) * coverage J S) (fun J _ ↦
      (entropyApproximable_coverage J).mul_nonneg _ (correction_nonneg J))
  have sum := ((entropyApproximable_profile tableLaw).smul_pos (5003 / 100) (by norm_num)).add corrections
  have scale := sum.smul_pos (log 2)⁻¹ (inv_pos.mpr (log_pos (by norm_num)))
  have formula (S : Finset (Fin 5)) :
      (log 2)⁻¹ * ((5003/100 : ℝ) * tableLaw.profile S +
        ∑ J : Finset (Fin 5), evaluate (correction J) * coverage J S) = (rawRank S : ℝ) := by
    rw [← correction_eval, residual_eval, add_comm (5003 / 100 * tableLaw.profile S),
      sub_add_cancel, ← mul_assoc,
      inv_mul_cancel₀ (log_pos (by norm_num : (1 : ℝ) < 2)).ne', one_mul]
  simpa only [formula] using scale

#print axioms rawRank_entropy
end CsirmazAudit.Counterexample175
