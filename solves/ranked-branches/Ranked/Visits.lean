import Ranked.Routing

/-!
# Counting sampled prefixes

Each visit halves a nonnegative score. It starts at one on the
event that the mass is at least t and at zero elsewhere. One fresh
particle decreases its expectation by at least a fraction t/2.
-/

noncomputable section
open MeasureTheory Real
namespace Ranked

variable {Ω : Type*} {Z : Array Ω} {F : Rays Ω}

def score (Z : Array Ω) (F : Rays Ω) (a : Host) (v : Address) (t : ℝ) (n : ℕ) (ω : Ω) :=
  if t ≤ weight Z a v ω then (1/2 : ℝ)^hits (fun i => F a i ω) v n else 0

theorem score_mem (Z : Array Ω) (F : Rays Ω) (a : Host) (v : Address) (t : ℝ) (n : ℕ)
    (ω : Ω) : score Z F a v t n ω ∈ Set.Icc 0 1 := by
  unfold score
  split
  · exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem halve (Z : Array Ω) (F : Rays Ω) (a : Host) (v : Address) (t : ℝ) (n : ℕ) (ω : Ω) :
    score Z F a v t (n+1) ω = score Z F a v t n ω -
      1/2 * (if visits (F a n ω) v then score Z F a v t n ω else 0) := by
  simp only [score, hits]
  split_ifs <;> simp
  ring

theorem hits_meas [MeasurableSpace Ω] (v : Address) {n : ℕ} {a : Host}
    (h : ∀ i, i < n → Measurable (F a i)) :
    Measurable (fun ω => hits (fun i => F a i ω) v n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih fun i hi => h i (by omega)).add
      (Measurable.ite (visible (h n (by omega)) v) measurable_const measurable_const)

theorem score_meas (Z : Array Ω) (F : Rays Ω) (a : Host) (v : Address) (t : ℝ) (n : ℕ) :
    Measurable[history Z F a n] (score Z F a v t n) := by
  let _ := history Z F a n
  exact Measurable.ite (measurableSet_le measurable_const (known a n v))
    ((measurable_of_countable (fun j : ℕ => (1/2:ℝ)^j)).comp
      (hits_meas v fun _ hi => past a hi)) measurable_const

namespace Splits
variable [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Row}
    (A : Splits μ ν Z) (R : Routing μ Z F)
include A R

omit [IsProbabilityMeasure μ] in
theorem full_history (a : Host) (n : ℕ) : history Z F a n ≤ m :=
  sup_le (A.available _) (iSup₂_le fun i _ => measurable_iff_comap_le.mp (R.meas a i))

theorem score_step (a : Host) (v : Address) (t : ℝ) (n : ℕ) :
    (∫ ω, score Z F a v t (n+1) ω ∂μ) ≤ exp (-t/2) * ∫ ω, score Z F a v t n ω ∂μ := by
  let Y := score Z F a v t n
  let J := fun ω => if visits (F a n ω) v then Y ω else 0
  have mY : Measurable Y := (score_meas _ _ _ _ _ _).mono (A.full_history R _ _) le_rfl
  have bY (ω : Ω) : Y ω ∈ Set.Icc 0 1 := score_mem _ _ _ _ _ _ _
  have iY := bounded mY 1 (μ := μ) (Filter.Eventually.of_forall bY)
  have mJ : Measurable J := Measurable.ite (visible (R.meas _ _) _) mY measurable_const
  have iJ : Integrable J μ := by
    refine bounded mJ 1 (Filter.Eventually.of_forall fun ω => ?_)
    unfold J
    split
    · exact bY _
    · exact ⟨le_rfl, zero_le_one⟩
  have iW : Integrable (fun ω => Y ω * weight Z a v ω) μ := by
    refine bounded (mY.mul (A.measurable_mass _ _ _)) 1 ?_
    filter_upwards [A.bounds] with ω h
    exact ⟨mul_nonneg (bY ω).1 (h _ _ _).1.le,
      mul_le_one₀ (bY ω).2 (h _ _ _).1.le (h _ _ _).2⟩
  have price : t * (∫ ω, Y ω ∂μ) ≤ ∫ ω, J ω ∂μ := by
    rw [show (∫ ω, J ω ∂μ) = _ from R.next a n v Y (score_meas _ _ _ _ _ _) bY,
      ← integral_const_mul]
    apply integral_mono (iY.const_mul _) iW
    intro ω
    by_cases e : t ≤ weight Z a v ω
    · change t * Y ω ≤ Y ω * weight Z a v ω
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left e (bY ω).1
    · simp only [Y, score, if_neg e, zero_mul, mul_zero, le_refl]
  have e : score Z F a v t (n+1) = fun ω => Y ω - 1/2 * J ω :=
    funext (halve _ _ _ _ _ _)
  rw [e, integral_sub iY (iJ.const_mul _), integral_const_mul]
  have pos : 0 ≤ ∫ ω, Y ω ∂μ := integral_nonneg fun _ => (bY _).1
  change (∫ ω, Y ω ∂μ) - 1/2*(∫ ω, J ω ∂μ) ≤ exp (-t/2)*(∫ ω, Y ω ∂μ)
  linarith only [price, mul_le_mul_of_nonneg_right (add_one_le_exp (-t/2)) pos]

theorem average_score (a : Host) (v : Address) (t : ℝ) (n : ℕ) :
    (∫ ω, score Z F a v t n ω ∂μ) ≤ exp (-t/2)^n := by
  induction n with
  | zero =>
    have m := (score_meas Z F a v t 0).mono (A.full_history R _ _) le_rfl
    have h := bounded m 1 (μ := μ) (Filter.Eventually.of_forall (score_mem _ _ _ _ _ _))
    have e := integral_mono h (integrable_const (1:ℝ)) (fun ω => (score_mem _ _ _ _ _ _ ω).2)
    simpa using e
  | succ n ih =>
    rw [pow_succ']
    exact (A.score_step R a v t n).trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

end Splits
end Ranked
