import Ranked.PathLaw

/-!
# One common budget

Approximate the discount x^s by a staircase in -log x. Squaring
*after* expectation is essential. The square of one step probability
tests the very same budget in both hosts. Cauchy–Schwarz costs at
most the number of steps.
-/

noncomputable section
open Real MeasureTheory Finset
namespace Ranked

/-- The mass passes the test for a logarithmic budget of d. -/
def passes (d : ℕ) (x : ℝ) : ℝ := if exp (-(d : ℝ)) ≤ x then 1 else 0

theorem passes_meas (d : ℕ) : Measurable (passes d) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

theorem passes_mem (d : ℕ) (x : ℝ) : passes d x ∈ Set.Icc (0:ℝ) 1 := by
  unfold passes
  split <;> simp

theorem passes_sq (d : ℕ) (x : ℝ) : (passes d x)^2 = passes d x := by
  unfold passes
  split <;> simp

def discount (d : ℕ) := exp (-(d:ℝ)*order)

theorem discount_pos (d : ℕ) : 0 < discount d := exp_pos _

theorem staircase (H : ℕ) {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) :
    x ^ order ≤ discount H + ∑ j ∈ range H, discount j * passes (j+1) x := by
  induction H with
  | zero => simpa [discount] using rpow_le_one p q order_pos.le
  | succ H ih =>
    rw [sum_range_succ]
    by_cases hit : exp (-((H+1:ℕ):ℝ)) ≤ x
    · rw [passes, if_pos hit, mul_one]
      linarith only [ih, discount_pos (H+1)]
    · have b : x ^ order ≤ discount (H+1) := by
        rw [discount, exp_mul]
        exact rpow_le_rpow p (le_of_not_ge hit) order_pos.le
      apply b.trans
      refine le_add_of_nonneg_right ?_
      rw [← sum_range_succ]
      exact sum_nonneg fun j _ => mul_nonneg (discount_pos j).le (passes_mem _ _).1

theorem window_sq (H : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range H, f j)^2 ≤ H * ∑ j ∈ range H, (f j)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1:ℝ)) f

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem bounded [IsFiniteMeasure μ] {Y : Ω → ℝ} (hm : Measurable Y) (C : ℝ)
    (hr : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0:ℝ) C) : Integrable Y μ := by
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards [hr] with ω h
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

variable [IsProbabilityMeasure μ]

theorem discounted_square {Y : Ω → ℝ} (hm : Measurable Y)
    (hr : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0:ℝ) 1) (H : ℕ) :
    (∫ ω, Y ω ^ order ∂μ)^2 ≤ 2*(discount H)^2 +
      2*H*∑ j ∈ range H, (discount j)^2 * (∫ ω, passes (j+1) (Y ω) ∂μ)^2 := by
  let f := fun j ω => discount j * passes (j+1) (Y ω)
  have hi (j : ℕ) : Integrable (f j) μ :=
    (bounded ((passes_meas (j+1)).comp hm) 1
      (Filter.Eventually.of_forall fun _ => passes_mem _ _)).const_mul _
  have h := bounded (hm.pow_const order) 1 (μ := μ)
    (hr.mono fun _ h => ⟨rpow_nonneg h.1 _, rpow_le_one h.1 h.2 order_pos.le⟩)
  have h₁ : 0 ≤ ∫ ω, Y ω ^ order ∂μ :=
    integral_nonneg_of_ae (hr.mono fun _ h => rpow_nonneg h.1 _)
  have u := integrable_finsetSum (range H) (fun j _ => hi j)
  have h₂ := integral_mono_ae h ((integrable_const (discount H)).add u)
    (hr.mono fun _ h => staircase H h.1 h.2)
  simp only [Pi.add_apply] at h₂
  rw [integral_add (integrable_const _) u, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun j _ => hi j)] at h₂
  let g := fun j => ∫ ω, f j ω ∂μ
  have e : (∑ j ∈ range H, (g j)^2) =
       ∑ j ∈ range H, (discount j)^2 * (∫ ω, passes (j+1) (Y ω) ∂μ)^2 := by
    apply sum_congr rfl
    intro j _
    simp only [g, f, integral_const_mul, mul_pow]
  rw [← e]
  refine (pow_le_pow_left₀ h₁ h₂ 2).trans ?_
  change (discount H + ∑ j ∈ range H, g j)^2 ≤ _
  nlinarith only [sq_nonneg (discount H - ∑ j ∈ range H, g j), window_sq H g]

end Ranked
