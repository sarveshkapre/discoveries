import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace IdempotentRounding

open Filter Topology

variable {A : Type*} [NormedCommRing A] [NormOneClass A]

private def step (a : A) : A := a ^ 2 * (3 - 2 * a)
private def defect (a : A) : A := a ^ 2 - a

private theorem norm_nat_bound (n : ℕ) : ‖(n : A)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ]
    exact (norm_add_le _ _).trans (by rw [norm_one]; gcongr)

private theorem step_move (a : A) :
    ‖step a - a‖ ≤ (2 * ‖a‖ + 1) * ‖defect a‖ := by
  have identity : step a - a = (1 - 2 * a) * defect a := by
    unfold step defect
    ring
  have h2 : ‖(2 : A)‖ ≤ 2 := by simpa using (norm_nat_bound (A := A) 2)
  rw [identity]
  calc
    ‖(1 - 2 * a) * defect a‖ ≤ ‖1 - 2 * a‖ * ‖defect a‖ := norm_mul_le _ _
    _ ≤ (2 * ‖a‖ + 1) * ‖defect a‖ := by
      gcongr
      have h := (norm_mul_le (2 : A) a).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg a))
      have h' := norm_sub_le (1 : A) (2 * a)
      rw [norm_one] at h'
      linarith

private theorem step_defect (a : A) :
    ‖defect (step a)‖ ≤ ‖defect a‖ ^ 2 * (3 + 4 * ‖defect a‖) := by
  have identity : defect (step a) = defect a ^ 2 * (4 * defect a - 3) := by
    unfold step defect
    ring
  have h3 : ‖(3 : A)‖ ≤ 3 := by simpa using (norm_nat_bound (A := A) 3)
  have h4 : ‖(4 : A)‖ ≤ 4 := by simpa using (norm_nat_bound (A := A) 4)
  rw [identity]
  calc
    ‖defect a ^ 2 * (4 * defect a - 3)‖
      ≤ ‖defect a ^ 2‖ * ‖4 * defect a - 3‖ := norm_mul_le _ _
    _ ≤ ‖defect a‖ ^ 2 * (3 + 4 * ‖defect a‖) := by
      gcongr
      · exact norm_pow_le _ _
      · have h := (norm_mul_le (4 : A) (defect a)).trans
          (mul_le_mul_of_nonneg_right h4 (norm_nonneg (defect a)))
        have h' := norm_sub_le (4 * defect a) (3 : A)
        linarith

/-- A small square-minus-self defect rounds to an actual idempotent.
The norm bounds are independent of the dimension of the algebra. -/
theorem exists_idempotent [CompleteSpace A] (a : A)
    (ha : ‖a‖ ≤ 1) (he : ‖a ^ 2 - a‖ ≤ (1 : ℝ) / 24) :
    ∃ b : A, b ^ 2 = b ∧ ‖b - a‖ ≤ (1 : ℝ) / 6 := by
  let seq : ℕ → A := Nat.rec a (fun _ x => step x)
  let q : ℝ := 1 / 7
  have hqpos : 0 ≤ q := by norm_num [q]
  have hqlt : q < 1 := by norm_num [q]
  have hpow (n : ℕ) : q ^ n ≤ 1 := pow_le_one₀ hqpos hqlt.le
  have localStep (n : ℕ)
      (hd : ‖seq n - a‖ ≤ (35/216 : ℝ) * (1 - q ^ n))
      (hw : ‖defect (seq n)‖ ≤ (1/24 : ℝ) * q ^ n) :
      ‖seq (n + 1) - seq n‖ ≤ (5/36 : ℝ) * q ^ n := by
    have hnorm : ‖seq n‖ ≤ 7/6 := by
      have ht := norm_add_le (seq n - a) a
      rw [sub_add_cancel] at ht
      nlinarith [pow_nonneg hqpos n]
    change ‖step (seq n) - seq n‖ ≤ _
    calc
      _ ≤ (2 * ‖seq n‖ + 1) * ‖defect (seq n)‖ := step_move _
      _ ≤ (10/3 : ℝ) * ((1/24 : ℝ) * q ^ n) := by gcongr; linarith
      _ = _ := by ring
  have estimates (n : ℕ) :
      ‖seq n - a‖ ≤ (35/216 : ℝ) * (1 - q ^ n) ∧
      ‖defect (seq n)‖ ≤ (1/24 : ℝ) * q ^ n := by
    induction n with
    | zero => simpa [seq, defect] using he
    | succ n ih =>
      rcases ih with ⟨hd, hw⟩
      constructor
      · have ht := norm_add_le (seq (n + 1) - seq n) (seq n - a)
        rw [sub_add_sub_cancel] at ht
        rw [pow_succ]
        linarith only [ht, localStep n hd hw, hd, show q = 1/7 from rfl]
      · have hemax : ‖defect (seq n)‖ ≤ 1/24 := by linarith [hpow n]
        have hfactor : ‖defect (seq n)‖ * (3 + 4 * ‖defect (seq n)‖) ≤ q := by
          calc
            _ ≤ (1/24 : ℝ) * (3 + 4 * (1/24 : ℝ)) := by gcongr
            _ ≤ q := by norm_num [q]
        change ‖defect (step (seq n))‖ ≤ _
        calc
          _ ≤ ‖defect (seq n)‖ ^ 2 * (3 + 4 * ‖defect (seq n)‖) := step_defect _
          _ = ‖defect (seq n)‖ *
              (‖defect (seq n)‖ * (3 + 4 * ‖defect (seq n)‖)) := by ring
          _ ≤ ((1/24 : ℝ) * q ^ n) * q := by gcongr
          _ = _ := by rw [pow_succ, mul_assoc]
  have hs : Summable (fun n : ℕ => (5/36 : ℝ) * q ^ n) :=
    (summable_geometric_of_lt_one hqpos hqlt).mul_left _
  have hc : CauchySeq seq := cauchySeq_of_dist_le_of_summable _ (fun n => by
    rw [dist_comm, dist_eq_norm]
    exact localStep n (estimates n).1 (estimates n).2) hs
  rcases cauchySeq_tendsto_of_complete hc with ⟨b, hlim⟩
  have hdlim : Tendsto (fun n => ‖defect (seq n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (estimates n).2) ?_
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos hqlt)
  have hdcontinuous := ((hlim.pow 2).sub hlim).norm
  have hzero := tendsto_nhds_unique hdcontinuous hdlim
  refine ⟨b, sub_eq_zero.mp (norm_eq_zero.mp hzero), ?_⟩
  apply le_of_tendsto (hlim.sub tendsto_const_nhds).norm
  exact Eventually.of_forall (fun n => by
    nlinarith [(estimates n).1, pow_nonneg hqpos n])

/-- Averaging the two same-output TV comparisons gives the simulator bound. -/
theorem simulatorBound (p d u v : ℝ)
    (h : p / 48 ≤ u + v) (hu : u ≤ 2 * d) (hv : v ≤ 2 * d) :
    p / 192 ≤ d := by linarith

end IdempotentRounding
