import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith

/-!
# A centered series of independent holding times

The natural filtration sees the increment indexed by n at time n,
so use inclusive partial sums. Bounded sums of variances give an L²
bound, hence the L¹ bound required by martingale convergence.
-/

open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal Topology
noncomputable section

namespace PA.Clock
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem series_converges {U : ℕ → Ω → ℝ} (meas : ∀ i, StronglyMeasurable (U i))
    (ind : iIndepFun U μ) (fin : ∀ i, MemLp (U i) 2 μ)
    (center : ∀ i, (∫ ω, U i ω ∂μ) = 0) {C : ℝ} (hC : 0 ≤ C)
    (budget : ∀ n, ∑ i ∈ range n, variance (U i) μ ≤ C) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n => ∑ i ∈ range (n+1), U i ω) atTop (𝓝 c) := by
  let M (n : ℕ) (ω : Ω) := ∑ i ∈ range (n+1), U i ω
  let ℱ := Filtration.natural U meas
  have lp (n : ℕ) : MemLp (M n) 2 μ := memLp_finsetSum _ fun i _ => fin i
  have mart : Martingale M ℱ μ := by
    have adapted : StronglyAdapted ℱ M := by
      intro n
      apply Finset.stronglyMeasurable_fun_sum
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact (Filtration.stronglyAdapted_natural meas i).mono (ℱ.mono hi')
    apply martingale_of_condExp_sub_eq_zero_nat adapted fun n => (lp n).integrable (by norm_num)
    intro n
    have eq : M (n+1) - M n = U (n+1) := by
      funext ω
      simp [M, sum_range_succ]
    rw [eq]
    have h := ind.condExp_natural_ae_eq_of_lt meas (Nat.lt_succ_self n)
    rw [center] at h
    exact h
  have var (n : ℕ) : (∫ ω, M n ω ^ 2 ∂μ) ≤ C := by
    have mean : (∫ ω, M n ω ∂μ) = 0 := by
      unfold M
      rw [integral_finsetSum _ fun i _ => (fin i).integrable (by norm_num)]
      simp [center]
    have eq : M n = ∑ i ∈ range (n+1), U i := by
      funext ω
      simp only [M, Finset.sum_apply]
    have h : variance (M n) μ ≤ C := by
      rw [eq, IndepFun.variance_sum (fun i _ => fin i)
        (fun _ _ _ _ hij => ind.indepFun hij)]
      exact budget _
    rw [variance_eq_integral (lp n).aemeasurable, mean] at h
    simpa only [sub_zero] using h
  let R : ℝ≥0 := ⟨1+C, by positivity⟩
  apply mart.submartingale.exists_ae_tendsto_of_bdd (R := R)
  intro n
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
    (mart.integrable n)]
  apply (ENNReal.ofReal_le_iff_le_toReal (ENNReal.coe_ne_top)).mpr
  rw [ENNReal.coe_toReal]
  have le : (∫ ω, ‖M n ω‖ ∂μ) ≤ ∫ ω, 1 + M n ω ^ 2 ∂μ := by
    apply integral_mono (mart.integrable n).norm ((integrable_const 1).add (lp n).integrable_sq)
    intro ω
    change ‖M n ω‖ ≤ 1 + M n ω ^ 2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (M n ω + 1)], by nlinarith [sq_nonneg (M n ω - 1)]⟩
  rw [integral_add (integrable_const _) (lp n).integrable_sq, integral_const, probReal_univ,
    one_smul] at le
  exact le.trans (add_le_add_right (var n) 1)

end PA.Clock
