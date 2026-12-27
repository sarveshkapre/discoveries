import Ranked.Brood

/-!
# A second moment estimate for finite sums

Separate identical and distinct terminal addresses. Replacing the
number of ordered distinct pairs by the square of the population
gives a convenient upper bound. The same estimate will combine
independent starts at the root.
-/

noncomputable section
open MeasureTheory Finset
namespace Ranked

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι]

theorem bounded_pair {X Y : Ω → ℝ} {A B : ℝ} (mx : Measurable X) (my : Measurable Y)
    (bx : ∀ ω, X ω ∈ Set.Icc 0 A) (by' : ∀ ω, Y ω ∈ Set.Icc 0 B) :
    Integrable (fun ω => X ω * Y ω) μ :=
  bounded (mx.mul my) (A*B) (Filter.Eventually.of_forall fun ω =>
    ⟨mul_nonneg (bx ω).1 (by' ω).1, mul_le_mul (bx ω).2 (by' ω).2
      (by' ω).1 ((bx ω).1.trans (bx ω).2)⟩)

theorem pair_bound (X : ι → Ω → ℝ) {C b : ℝ} {D : ι → ℝ}
    (mx : ∀ i, Measurable (X i)) (bx : ∀ i ω, X i ω ∈ Set.Icc 0 C)
    (diag : ∀ i, (∫ ω, (X i ω)^2 ∂μ) ≤ D i)
    (off : ∀ i j, i ≠ j → (∫ ω, X i ω * X j ω ∂μ) ≤ b^2) :
    (∫ ω, (∑ i, X i ω)^2 ∂μ) ≤ ∑ i, D i + (Fintype.card ι : ℝ)^2 * b^2 := by
  classical
  have h (i j : ι) : Integrable (fun ω => X i ω * X j ω) μ :=
    bounded_pair (mx i) (mx j) (bx i) (bx j)
  have t (i j : ι) : (∫ ω, X i ω * X j ω ∂μ) ≤ (if i = j then D i else 0) + b^2 := by
    by_cases e : i = j
    · subst j
      rw [if_pos rfl]
      simp only [← sq]
      exact (diag i).trans (le_add_of_nonneg_right (sq_nonneg _))
    · rw [if_neg e, zero_add]
      exact off i j e
  simp only [sq (∑ _ : ι, _), sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then D i else 0) + b^2) := by
      refine sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => h i j)]
      exact sum_le_sum fun j _ => t i j
    _ = _ := by simp [sum_add_distrib, sq, mul_assoc]

/-- A lower deviation from the prescribed expectation. Unlike a
second moment argument for survival, the error here decreases as
more starts are included. -/
theorem chebyshev {X : Ω → ℝ} {C a V : ℝ} (ha : 0 < a)
    (mx : Measurable X) (bx : ∀ ω, X ω ∈ Set.Icc 0 C)
    (first : (∫ ω, X ω ∂μ) = a) (second : (∫ ω, X ω ^ 2 ∂μ) ≤ V + a^2) :
    (a/2)^2 * μ.real {ω | X ω < a/2} ≤ V := by
  have i := bounded mx C (μ := μ) (Filter.Eventually.of_forall bx)
  have j : Integrable (fun ω => X ω ^ 2) μ := by
    simp only [sq]
    exact bounded_pair mx mx bx bx
  have e : (fun ω => (X ω - a)^2) = fun ω => X ω ^ 2 - 2*a * X ω + a^2 := by
    funext ω
    ring
  have k : Integrable (fun ω => (X ω - a)^2) μ := by
    rw [e]
    exact (j.sub (i.const_mul _)).add (integrable_const _)
  have bound := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) k ((a/2)^2)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _))
    (bound.trans ?_)
  · intro ω h
    change X ω < a/2 at h
    change (a/2)^2 ≤ (X ω - a)^2
    nlinarith only [h, ha]
  · have ii : Integrable (fun ω => X ω ^ 2 - 2*a*X ω) μ := j.sub (i.const_mul _)
    rw [e, integral_add ii (integrable_const _),
      integral_sub j (i.const_mul _), integral_const_mul, first, integral_const,
      probReal_univ, one_smul]
    linarith only [second]

end Ranked
