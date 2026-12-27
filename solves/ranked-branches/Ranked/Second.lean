import Ranked.Squares

/-!
# Uniform second moment along the block process

For the same child twice, keep its probability of passing. For two
different children, forget both tests. Their descendant processes
are independent, even if the paths to the children are not.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
namespace Ranked

def spread (r : ℕ) (m : ℝ) := 1 + width r ^ 2 / (m^2 - m)

theorem spread_one (r : ℕ) {m : ℝ} (hm : 1 < m) : 1 ≤ spread r m := by
  have h : 0 < m^2 - m := by nlinarith
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h.le)

theorem absorbs (r l : ℕ) {m : ℝ} (hm : 1 < m) :
    m * (spread r m * (m^l)^2) + (width r)^2 * (m^l)^2 ≤
      spread r m * (m^(l+1))^2 := by
  have h : 0 < m^2 - m := by nlinarith
  have k : width r ^ 2 ≤ spread r m * (m^2-m) := by
    rw [spread, add_mul, div_mul_cancel₀ _ h.ne']
    linarith
  rw [pow_succ m l]
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg (m^l))]

namespace Splits
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Row} {Z : Array Ω} (A : Splits μ ν Z)
include A

theorem separate_starts (r d l : ℕ) {u v : Address} (len : u.length = v.length)
    (hne : u ≠ v) :
    (∫ ω, brood Z r d l u ω * brood Z r d l v ω ∂μ) = (mean μ Z r d ^ l)^2 := by
  have h := A.separate (brood_field r d l u) (brood_field r d l v)
      (cones_disjoint len hne)
  rw [h.integral_fun_mul_eq_mul_integral (A.brood_meas _ _ _ _).aestronglyMeasurable
    (A.brood_meas _ _ _ _).aestronglyMeasurable, A.first, A.first, sq]

omit [IsProbabilityMeasure μ] in
theorem diagonal {r : ℕ} (d l : ℕ) (v : Address) (w : Word r) :
    (∫ ω, (keep Z d v w ω * brood Z r d l (v++word w) ω)^2 ∂μ) =
      (∫ ω, keep Z d v w ω ∂μ) * ∫ ω, (brood Z r d l (v++word w) ω)^2 ∂μ := by
  have h : IndepFun (keep Z d v w) (fun ω => brood Z r d l (v++word w) ω ^ 2) μ :=
    (A.fresh d l v w).comp measurable_id (measurable_id.pow_const 2)
  simp only [mul_pow, keep_sq]
  exact h.integral_fun_mul_eq_mul_integral (A.keep_meas _ _ _).aestronglyMeasurable
    ((A.brood_meas _ _ _ _).pow_const 2).aestronglyMeasurable

theorem off_diagonal {r : ℕ} (d l : ℕ) (v : Address) (u w : Word r) (hne : u ≠ w) :
    (∫ ω, keep Z d v u ω * brood Z r d l (v++word u) ω *
      (keep Z d v w ω * brood Z r d l (v++word w) ω) ∂μ) ≤ (mean μ Z r d ^ l)^2 := by
  have len : (v++word u).length = (v++word w).length := by simp [word_len]
  have ne : v++word u ≠ v++word w := by
    intro e
    exact hne (word_inj (List.append_cancel_left e))
  rw [← A.separate_starts r d l len ne]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun ω =>
      mul_nonneg (mul_nonneg (keep_mem _ _ _ _ _).1 (brood_mem _ _ _ _ _ _).1)
        (mul_nonneg (keep_mem _ _ _ _ _).1 (brood_mem _ _ _ _ _ _).1)
  · exact bounded_pair (A.brood_meas _ _ _ _) (A.brood_meas _ _ _ _)
      (brood_mem _ _ _ _ _) (brood_mem _ _ _ _ _)
  · exact Filter.Eventually.of_forall fun ω =>
      mul_le_mul (mul_le_of_le_one_left (brood_mem _ _ _ _ _ _).1 (keep_mem _ _ _ _ _).2)
        (mul_le_of_le_one_left (brood_mem _ _ _ _ _ _).1 (keep_mem _ _ _ _ _).2)
        (mul_nonneg (keep_mem _ _ _ _ _).1 (brood_mem _ _ _ _ _ _).1)
        (brood_mem _ _ _ _ _ _).1

theorem second {r d : ℕ} (hm : 1 < mean μ Z r d) (l : ℕ) (v : Address) :
    (∫ ω, (brood Z r d l v ω)^2 ∂μ) ≤ spread r (mean μ Z r d) * (mean μ Z r d ^ l)^2 := by
  induction l generalizing v with
  | zero => simpa [brood] using spread_one r hm
  | succ l ih =>
    let m := mean μ Z r d
    let X := fun (w : Word r) ω => keep Z d v w ω * brood Z r d l (v++word w) ω
    let D := fun (w : Word r) => (∫ ω, keep Z d v w ω ∂μ) * (spread r m * (m^l)^2)
    have diag (w : Word r) : (∫ ω, X w ω ^ 2 ∂μ) ≤ D w := by
      unfold X D
      rw [A.diagonal]
      exact mul_le_mul_of_nonneg_left (ih _)
        (integral_nonneg fun _ => (keep_mem _ _ _ _ _).1)
    have mx (w : Word r) : Measurable (X w) :=
      (A.keep_meas _ _ _).mul (A.brood_meas _ _ _ _)
    have bx (w : Word r) (ω : Ω) : X w ω ∈ Set.Icc 0 (width r ^ l) :=
      ⟨mul_nonneg (keep_mem _ _ _ _ _).1 (brood_mem _ _ _ _ _ _).1,
       (mul_le_of_le_one_left (brood_mem _ _ _ _ _ _).1 (keep_mem _ _ _ _ _).2).trans
         (brood_mem _ _ _ _ _ _).2⟩
    refine (pair_bound X mx bx diag (A.off_diagonal d l v)).trans ?_
    unfold D
    rw [← sum_mul, A.keep_mean, word_count]
    exact absorbs _ _ hm

end Splits
end Ranked
