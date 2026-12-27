import Growth.Clocks
import Growth.Lower

/-!
# Growth of matches under a branching representation

This file is the caller's interface. Read `Trees`, `Edge` and `Repeat`
for the model obligations. The upper bounds do not require a successful
lower construction. Only the two limits use the repeated-block law.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal

namespace PA.Growth
open Frontier

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {f : BirthRate} {F T : Mean (k+1) f.alpha}
    {W : ℕ → Budget (k+1) → Ω → ℝ} {Y : ℝ → Ω → ℝ} {X : ℕ → Ω → ℝ}
    {Z : Ω → Clock.Array (k+1)}

/-- The discrete optimum and the time process are coupled by the holding
times. The independent array records no choices of winning vertices. -/
structure Edge (μ : Measure Ω) (f : BirthRate) (X : ℕ → Ω → ℝ)
    (Y : ℝ → Ω → ℝ) (Z : Ω → Clock.Array (k+1)) : Prop where
  rows : Clock.Rows μ f Z
  measurable : ∀ n, Measurable (X n)
  size : ∀ n, 2 ≤ n → ∀ᵐ ω ∂μ, 0 ≤ X n ω ∧ X n ω ≤ n
  independent : ∀ n, 2 ≤ n → IndepFun Z (X n) μ
  fits : ∀ n, 2 ≤ n → ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ,
    (∀ i, (∑ j ∈ Finset.range (n-2), Z ω i j) ≤ t) → X n ω ≤ Y t ω

/-- Lower-bound input. The same match can be started repeatedly at
fresh addresses in the first host and its counterparts in the others. -/
def Repeat (μ : Measure Ω) (F : Mean (k+1) f.alpha)
    (X : ℕ → Ω → ℝ) (Z : Ω → Clock.Array (k+1)) :=
  ∀ (h : ℕ) (s : ℝ≥0), 0 < h → 0 < s → 1 < F.value h (diagonal (k+1) s) →
    Block.Trials μ X (Clock.earliest Z) s (F.value h (diagonal (k+1) s))

variable [IsProbabilityMeasure μ]

/-- Build a single event of probability at least one half, simultaneously
valid at every n, using the actual exponential clocks. -/
def Edge.coupling (E : Edge μ f X Y Z) (nonneg : ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ, 0 ≤ Y t ω) :
    Coupling μ X Y f.alpha where
  c := E.rows.allowance.choose
  delay := Nat.cast_nonneg _
  A _ := Z ⁻¹' Clock.close f (k+1) E.rows.allowance.choose
  measurable := E.measurable
  size := E.size
  nonneg := nonneg
  event _ _ := (Clock.close_measurable _ _ _).preimage E.rows.measurable
  likely _ _ := E.rows.allowance.choose_spec
  independent n hn := (E.independent n hn).comp
    (φ := (Clock.close f (k+1) E.rows.allowance.choose).indicator
      (1 : Clock.Array (k+1) → ℝ)) (ψ := id)
    (measurable_const.indicator (Clock.close_measurable _ _ _)) measurable_id
  fits n hn := by
    let b := E.rows.allowance.choose
    have ht := clockTime_nonneg f.alpha_pos (Nat.cast_nonneg (α := ℝ) b) hn
    filter_upwards [E.fits n hn _ ht] with ω hw
    intro h
    apply hw
    intro i
    have habs := (abs_le.mp (h i n hn)).2
    unfold clockTime
    linarith only [habs]

/-- The lower power estimate, with no moment bound on the final optimum
among the assumptions. -/
theorem Edge.lower (E : Edge μ f X Y Z) (R : Repeat μ F X Z) :
    LowerPowers μ X (F.gamma/f.alpha) :=
  Repetitions.lower ⟨E.rows.limit, R⟩

/-- Conclusions about the actual random variables on the common space. -/
structure Rate (μ : Measure Ω) (X : ℕ → Ω → ℝ) (β : ℝ) : Prop where
  almost_sure : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => log (X n ω) / log n) atTop (𝓝 β)
  moment : ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    Integrable (fun ω => X n ω ^ q) μ ∧
      (∫ ω, X n ω ^ q ∂μ) ^ q⁻¹ ≤ C * (n:ℝ)^β
  moment_limit : ∀ q : ℝ, 0 < q →
    Tendsto (fun n : ℕ => log (∫ ω, X n ω ^ q ∂μ) / (q * log n)) atTop (𝓝 β)
  tail : ∀ ρ A : ℝ, 0 < ρ → 0 < A →
    ∀ᶠ n : ℕ in atTop, μ.real {ω | (n:ℝ)^(β + ρ) ≤ X n ω} ≤ (n:ℝ)^(-A)

/-- Both limits and the log-free moment bound. This is a conditional
theorem. In particular the branching representation carries the laws
of the fixed-address restarts, the disjoint match and its colouring. -/
theorem rate (D : Trees μ f F T W Y) (E : Edge μ f X Y Z) (R : Repeat μ F X Z) :
    Rate μ X (F.gamma / f.alpha) := by
  let L := E.coupling D.nonneg
  have high := L.highMoments f.alpha_pos D.timeMoments
  have lo := E.lower R
  exact ⟨high.ae_log_limit L.measurable L.pos lo, fun _ => D.moments L,
    fun _ => high.log_moment_limit L.measurable L.pos lo, fun _ _ => D.tail L⟩

end PA.Growth
