import Growth.Span
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Martingale.Basic

/-!
# A successful block repetition

Start a normalized branching process with mean one. On histories that
are still above a half, keep the surplus over a half. Its integral
can only increase: removing a failing history discards a deficit.
The second moment then gives one probability bound at every horizon.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
noncomputable section
namespace PA.Block

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ}

/-- The starting value is handled separately. -/
def safe (M : ℕ → Ω → ℝ) : ℕ → Set Ω
  | 0 => univ
  | n+1 => safe M n ∩ {ω | 1/2 ≤ M (n+1) ω}

/-- The event of retaining at least half the target at every positive step. -/
def wins (M : ℕ → Ω → ℝ) : Set Ω := ⋂ n, safe M n

theorem safe_anti (M : ℕ → Ω → ℝ) : Antitone (safe M) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [safe]
  exact inter_subset_left

theorem wins.step {ω : Ω} (hw : ω ∈ wins M) (n : ℕ) (hn : 1 ≤ n) : 1/2 ≤ M n ω := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := mem_iInter.mp hw (j+1)
  rw [safe] at h
  exact h.2

theorem safe_at (mart : Martingale M ℱ μ) (n : ℕ) : MeasurableSet[ℱ n] (safe M n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    rw [safe]
    exact (ℱ.mono (Nat.le_succ n) _ ih).inter (measurableSet_le
      measurable_const (mart.stronglyMeasurable (n+1)).measurable)

theorem safe_measurable (mart : Martingale M ℱ μ) (n : ℕ) : MeasurableSet (safe M n) :=
  ℱ.le n _ (safe_at mart n)

theorem wins_measurable (mart : Martingale M ℱ μ) : MeasurableSet (wins M) :=
  MeasurableSet.iInter (safe_measurable mart)

variable [IsProbabilityMeasure μ]

private theorem surplus (mart : Martingale M ℱ μ)
    (mean : (∫ ω, M 0 ω ∂μ) = 1) (n : ℕ) :
    1/2 ≤ ∫ ω in safe M n, M n ω - 1/2 ∂μ := by
  induction n with
  | zero =>
    rw [safe, setIntegral_univ, integral_sub (mart.integrable 0) (integrable_const _),
      mean, integral_const, probReal_univ, one_smul]
    norm_num
  | succ n ih =>
    have i (j : ℕ) : Integrable (fun ω => M j ω - 1/2) μ :=
      (mart.integrable j).sub (integrable_const _)
    have eq : (∫ ω in safe M n, M n ω - 1/2 ∂μ) =
        ∫ ω in safe M n, M (n+1) ω - 1/2 ∂μ := by
      rw [integral_sub (mart.integrable n).integrableOn (integrable_const _),
        integral_sub (mart.integrable (n+1)).integrableOn (integrable_const _),
        mart.setIntegral_eq (Nat.le_succ n) (safe_at mart n)]
    refine (ih.trans eq.le).trans ?_
    rw [← integral_indicator (safe_measurable mart n),
      ← integral_indicator (safe_measurable mart (n+1))]
    apply integral_mono ((i (n+1)).indicator (safe_measurable mart n))
      ((i (n+1)).indicator (safe_measurable mart (n+1)))
    intro ω
    by_cases h : ω ∈ safe M n
    · by_cases hj : (1:ℝ)/2 ≤ M (n+1) ω
      · have hj' : ω ∈ safe M (n+1) := by rw [safe]; exact ⟨h, hj⟩
        rw [indicator_of_mem h, indicator_of_mem hj']
      · have hj' : ω ∉ safe M (n+1) := by rw [safe]; exact fun a => hj a.2
        rw [indicator_of_mem h, indicator_of_notMem hj']
        exact sub_nonpos.mpr (not_le.mp hj).le
    · simp [safe, h]

private theorem safe_mass {C : ℝ} (hC : 0 < C) (mart : Martingale M ℱ μ)
    (mean : (∫ ω, M 0 ω ∂μ) = 1)
    (finite : ∀ n, Integrable (fun ω => M n ω ^ 2) μ)
    (second : ∀ n, (∫ ω, M n ω ^ 2 ∂μ) ≤ C) (n : ℕ) :
    1/(4*C) ≤ μ.real (safe M n) := by
  have h₁ := surplus mart mean n
  have h₂ : (∫ ω in safe M n, M n ω ^ 2 ∂μ) ≤ C :=
    (setIntegral_le_integral (finite n) (Eventually.of_forall fun _ => sq_nonneg _)).trans
      (second n)
  have sq : (∫ ω in safe M n, 4*C * (M n ω - 1/2) ∂μ) ≤
      ∫ ω in safe M n, M n ω ^ 2 + (2*C)^2 ∂μ := by
    apply integral_mono (((mart.integrable n).sub (integrable_const _)).const_mul _).integrableOn
      (((finite n).add (integrable_const _)).integrableOn)
    intro ω
    change 4*C*(M n ω - 1/2) ≤ M n ω^2 + (2*C)^2
    nlinarith [sq_nonneg (M n ω - 2*C)]
  rw [integral_const_mul, integral_add (finite n).integrableOn (integrable_const _),
    setIntegral_const, smul_eq_mul] at sq
  apply (div_le_iff₀ (by positivity : 0 < 4*C)).mpr
  apply le_of_mul_le_mul_left _ hC
  linarith only [sq, h₂, mul_le_mul_of_nonneg_left h₁ hC.le]

/-- No martingale limit is needed. The success event concerns all
horizons simultaneously. -/
theorem wins_mass {C : ℝ} (hC : 0 < C) (mart : Martingale M ℱ μ)
    (mean : (∫ ω, M 0 ω ∂μ) = 1)
    (finite : ∀ n, Integrable (fun ω => M n ω ^ 2) μ)
    (second : ∀ n, (∫ ω, M n ω ^ 2 ∂μ) ≤ C) :
    ENNReal.ofReal (1/(4*C)) ≤ μ (wins M) := by
  apply ge_of_tendsto (tendsto_measure_iInter_atTop
    (fun n => (safe_measurable mart n).nullMeasurableSet) (safe_anti M) ⟨0, by finiteness⟩)
  exact Eventually.of_forall fun n => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ (safe M n))).mpr
    (safe_mass hC mart mean finite second n)

/-- Independent trials with a uniform positive success probability suffice. -/
theorem some_trial {S : ℕ → Set Ω} (meas : ∀ j, MeasurableSet (S j))
    (ind : iIndepSet S μ) {a : ℝ≥0∞} (ha : 0 < a) (mass : ∀ j, a ≤ μ (S j)) :
    ∀ᵐ ω ∂μ, ∃ j, ω ∈ S j := by
  have div : ∑' j, μ (S j) = ∞ := by
    apply top_unique
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) ha.ne']
    exact ENNReal.tsum_le_tsum mass
  have full : μ (⋃ j, S j) = 1 := by
    apply le_antisymm (prob_le_one)
    rw [← measure_limsup_eq_one meas ind div]
    exact measure_mono limsup_le_iSup
  have ae : ∀ᵐ ω ∂μ, ω ∈ ⋃ j, S j := ae_iff.mpr
    ((prob_compl_eq_zero_iff (MeasurableSet.iUnion meas)).mpr full)
  simpa only [mem_iUnion] using ae

end PA.Block
