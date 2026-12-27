import Growth.Rates
import Growth.DegreeMoments

/-!
# Comparing a growth rate to the degree-attachment experiment

For two hosts the intended bridge is equality of the means. For more
hosts it suffices to forget all but the first two. A raw-mean comparison
alone is enough and makes the point at which the laws must agree explicit.
-/

noncomputable section
open MeasureTheory Filter Real
namespace PA.Degree
open Growth Frontier

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}

/-- Any almost sure lower exponent of a process dominated in mean by
the two-draw experiment stays uniformly below one. -/
theorem exponent_le {β : ℝ} (low : LowerPowers μ X β)
    (meas : ∀ n, Measurable (X n))
    (size : ∀ n, 2 ≤ n → ∀ᵐ ω ∂μ, 0 ≤ X n ω ∧ X n ω ≤ n)
    (mean : ∀ n, 2 ≤ n → (∫ ω, X n ω ∂μ) ≤ independentMoment n 1) :
    β ≤ 1 - saving := by
  by_contra! gap
  obtain ⟨a, ha, ha'⟩ := exists_between gap
  have pos (n : ℕ) (hn : 2 ≤ n) : ∀ᵐ ω ∂μ, 0 ≤ X n ω :=
    (size n hn).mono fun _ h => h.1
  have ix (n : ℕ) (hn : 2 ≤ n) : Integrable (fun ω => X n ω ^ (1:ℝ)) μ := by
    simpa only [rpow_one] using (integrable_const (μ := μ) (n:ℝ)).mono_nonneg
      (meas n).aestronglyMeasurable (pos n hn) ((size n hn).mono fun _ h => h.2)
  have lo := low.eventually_raw_ge meas pos ha' zero_lt_one ix
  have hi := scale_lt (C := 1 + constant) ha
  obtain ⟨n, ⟨h, e⟩, hn⟩ := ((lo.and hi).and (eventually_ge_atTop 2)).exists
  simp only [raw, mul_one, rpow_one] at h
  have upper := independent_moment_gap hn zero_lt_one
  rw [loss, min_self, mul_one] at upper
  exact (not_le_of_gt e) ((h.trans (mean n hn)).trans upper)

/-- Connect the repeated-block lower construction to this concrete
upper bound. The assumption is stated at the level of a single mean. -/
theorem degree_rate_lt_one {k : ℕ} {f : BirthRate}
    {F : Mean (k+1) f.alpha} {Y : ℝ → Ω → ℝ} {Z : Ω → Clock.Array (k+1)}
    (E : Edge μ f X Y Z) (R : Repeat μ F X Z)
    (mean : ∀ n, 2 ≤ n → (∫ ω, X n ω ∂μ) ≤ independentMoment n 1) :
    F.gamma / f.alpha < 1 :=
  (exponent_le (E.lower R) E.measurable E.size mean).trans_lt (sub_lt_self _ saving_pos)

end PA.Degree
