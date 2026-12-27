import Ranked.Selection

/-!
# Restart at the end of a block

A word is kept if both path masses pass. With no blocks remaining
we count the current endpoint once. The children at the end of a
block have fresh split vectors, so their expected counts multiply
the one-block mean.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
namespace Ranked

/-- Number of candidate words per block as a real number. -/
def width (r : ℕ) : ℝ := 20^r

theorem width_pos (r : ℕ) : 0 < width r := by unfold width; positivity

theorem word_count (r : ℕ) : (Fintype.card (Word r) : ℝ) = width r := by
  rw [word_card, Nat.cast_pow, Nat.cast_ofNat, width]

variable {Ω : Type*} {Z : Array Ω} {r : ℕ}

/-- The two tests use the same word, relative to the same start. -/
def keep (Z : Array Ω) (d : ℕ) (v : Address) (w : Word r) (ω : Ω) : ℝ :=
  passes d (mass Z 0 v (word w) ω) * passes d (mass Z 1 v (word w) ω)

theorem keep_mem (Z : Array Ω) (d : ℕ) (v : Address) (w : Word r) (ω : Ω) :
    keep Z d v w ω ∈ Set.Icc (0:ℝ) 1 := by
  have p := passes_mem d (mass Z 0 v (word w) ω)
  have q := passes_mem d (mass Z 1 v (word w) ω)
  exact ⟨mul_nonneg p.1 q.1, mul_le_one₀ p.2 q.1 q.2⟩

theorem keep_sq (Z : Array Ω) (d : ℕ) (v : Address) (w : Word r) (ω : Ω) :
    keep Z d v w ω ^ 2 = keep Z d v w ω := by
  rw [keep, mul_pow, passes_sq, passes_sq]

theorem keep_field (d : ℕ) (v : Address) (w : Word r) :
    Measurable[field Z (block v (word w).length)] (keep Z d v w) :=
  ((passes_meas d).comp (in_block _ _ _)).mul ((passes_meas d).comp (in_block _ _ _))

/-- Count the endpoints surviving all individual budget tests. -/
def brood (Z : Array Ω) (r d : ℕ) : ℕ → Address → Ω → ℝ
  | 0, _, _ => 1
  | l+1, v, ω => ∑ w : Word r, keep Z d v w ω * brood Z r d l (v++word w) ω

theorem brood_field (r d l : ℕ) (v : Address) :
    Measurable[field Z (cone v)] (brood Z r d l v) := by
  induction l generalizing v with
  | zero => exact measurable_const
  | succ l ih =>
    refine Finset.measurable_sum univ fun w _ => Measurable.mul ?_ ?_
    · exact (keep_field _ _ _).mono (field_mono (fun _ h => h.1)) le_rfl
    · exact (ih _).mono (field_mono (cone_mono v (word w))) le_rfl

theorem brood_mem (Z : Array Ω) (r d l : ℕ) (v : Address) (ω : Ω) :
    brood Z r d l v ω ∈ Set.Icc 0 (width r ^ l) := by
  induction l generalizing v with
  | zero => simp [brood]
  | succ l ih =>
    rw [brood, pow_succ']
    constructor
    · exact sum_nonneg fun w _ => mul_nonneg (keep_mem _ _ _ _ _).1 (ih _).1
    · have h := sum_le_card_nsmul univ (fun w : Word r =>
          keep Z d v w ω * brood Z r d l (v++word w) ω) (width r ^ l)
          (fun w _ => (mul_le_of_le_one_left (ih _).1 (keep_mem _ _ _ _ _).2).trans (ih _).2)
      rwa [nsmul_eq_mul, card_univ, word_count] at h

namespace Splits
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Row} (A : Splits μ ν Z)
include A

theorem shift_cost (d : ℕ) (v : Address) (w : Word r) :
    (∫ ω, keep Z d v w ω ∂μ) =
      (∫ ω, passes d (mass Z 0 [] (word w) ω) ∂μ)^2 := by
  have h := (A.distinct v (word w)).comp (passes_meas d) (passes_meas d)
  have e (a : Host) : (∫ ω, passes d (mass Z a v (word w) ω) ∂μ) =
      ∫ ω, passes d (mass Z 0 [] (word w) ω) ∂μ :=
    ((A.same_path a 0 v [] (word w)).comp (passes_meas d)).integral_eq
  have m (a : Host) := (passes_meas d).comp (A.measurable_mass a v (word w))
  rw [sq]
  conv_rhs => lhs; rw [← e 0]
  conv_rhs => rhs; rw [← e 1]
  exact h.integral_fun_mul_eq_mul_integral (m 0).aestronglyMeasurable
    (m 1).aestronglyMeasurable

theorem keep_mean (r d : ℕ) (v : Address) :
    (∑ w : Word r, ∫ ω, keep Z d v w ω ∂μ) = mean μ Z r d := by
  exact sum_congr rfl fun w _ => A.shift_cost d v w

omit [IsProbabilityMeasure μ] in
theorem keep_meas (d : ℕ) (v : Address) (w : Word r) : Measurable (keep Z d v w) :=
  (keep_field _ _ _).mono (A.available _) le_rfl

omit [IsProbabilityMeasure μ] in
theorem brood_meas (r d l : ℕ) (v : Address) : Measurable (brood Z r d l v) :=
  (brood_field _ _ _ _).mono (A.available _) le_rfl

omit [IsProbabilityMeasure μ] in
theorem fresh (d l : ℕ) (v : Address) (w : Word r) :
    IndepFun (keep Z d v w) (brood Z r d l (v++word w)) μ :=
  A.separate (keep_field _ _ _) (brood_field _ _ _ _) (block_disjoint _ _)

theorem first (r d l : ℕ) (v : Address) :
    (∫ ω, brood Z r d l v ω ∂μ) = mean μ Z r d ^ l := by
  induction l generalizing v with
  | zero => simp [brood]
  | succ l ih =>
    simp only [brood]
    rw [integral_finsetSum, pow_succ', ← A.keep_mean r d v, sum_mul]
    · apply sum_congr rfl
      intro w _
      rw [(A.fresh d l v w).integral_fun_mul_eq_mul_integral
        (A.keep_meas _ _ _).aestronglyMeasurable (A.brood_meas _ _ _ _).aestronglyMeasurable,
        ih, A.keep_mean]
    · intro w _
      exact (A.fresh d l v w).integrable_mul
        (bounded (A.keep_meas _ _ _) 1 (Filter.Eventually.of_forall fun _ => keep_mem _ _ _ _ _))
        (bounded (A.brood_meas _ _ _ _) (width r^l)
          (Filter.Eventually.of_forall fun _ => brood_mem _ _ _ _ _ _))

end Splits
end Ranked
