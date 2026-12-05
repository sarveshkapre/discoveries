import RankPrimal
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Finite probability laws and rational empirical approximation. Entropies
use the natural logarithm, which leaves every entropy ratio unchanged. -/
namespace CsirmazAudit
open Filter Topology Real

structure FiniteLaw (A : Type) [Fintype A] where
  prob : A → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  total : ∑ a, prob a = 1

noncomputable def entropy {A : Type} [Fintype A] (mass : A → ℝ) : ℝ :=
  ∑ a, negMulLog (mass a)

noncomputable def margin {A B : Type} [Fintype A] [DecidableEq B] (f : A → B)
    (mass : A → ℝ) (b : B) : ℝ := ∑ a, if f a = b then mass a else 0

theorem marginal_entropy_tendsto {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (mass : ℕ → A → ℝ) (p : A → ℝ)
    (t : ∀ a, Tendsto (fun n ↦ mass n a) atTop (𝓝 (p a))) :
    Tendsto (fun n ↦ entropy (margin f (mass n))) atTop (𝓝 (entropy (margin f p))) := by
  classical
  have sum_limit {I : Type} (s : Finset I) (x : I → ℕ → ℝ) (v : I → ℝ)
      (h : ∀ i, Tendsto (x i) atTop (𝓝 (v i))) :
      Tendsto (fun n ↦ ∑ i ∈ s, x i n) atTop (𝓝 (∑ i ∈ s, v i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih
  apply sum_limit
  intro b
  apply Real.continuous_negMulLog.continuousAt.tendsto.comp
  refine sum_limit Finset.univ _ _ (fun a ↦ ?_)
  by_cases e : f a = b
  · simpa only [if_pos e] using t a
  · simp [e]

noncomputable def roundedCount {A : Type} [Fintype A] (law : FiniteLaw A) (n : ℕ) (a : A) : ℕ :=
  ⌊(n : ℝ) * law.prob a⌋₊ + 1

noncomputable def roundedDenom {A : Type} [Fintype A] (law : FiniteLaw A) (n : ℕ) : ℕ :=
  ∑ a, roundedCount law n a

noncomputable def roundedMass {A : Type} [Fintype A] (law : FiniteLaw A) (n : ℕ) (a : A) : ℝ :=
  (roundedCount law n a : ℝ) / roundedDenom law n

theorem roundedMass_tendsto {A : Type} [Fintype A] (law : FiniteLaw A) (a : A) :
    Tendsto (fun n ↦ roundedMass law n a) atTop (𝓝 (law.prob a)) := by
  have inv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have unnormalized (a : A) :
      Tendsto (fun n : ℕ ↦ (roundedCount law n a : ℝ) / n) atTop (𝓝 (law.prob a)) := by
    have upper := (tendsto_const_nhds (x := law.prob a)).add inv
    rw [add_zero] at upper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      apply (le_div_iff₀ pos).mpr
      rw [roundedCount, Nat.cast_add, Nat.cast_one, mul_comm]
      exact (Nat.lt_floor_add_one _).le
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [roundedCount, Nat.cast_add, Nat.cast_one, add_div, add_le_add_iff_right]
      apply (div_le_iff₀ pos).mpr
      rw [mul_comm]
      exact Nat.floor_le (mul_nonneg (law.nonneg a) pos.le)
  have sum_limit (S : Finset A) :
      Tendsto (fun n : ℕ ↦ ∑ a ∈ S, (roundedCount law n a : ℝ) / n) atTop
        (𝓝 (∑ a ∈ S, law.prob a)) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => simpa only [Finset.sum_insert ha] using (unnormalized a).add ih
  have denominator := sum_limit Finset.univ
  simp only [← Finset.sum_div, ← Nat.cast_sum, law.total] at denominator
  change Tendsto (fun n : ℕ ↦ (roundedDenom law n : ℝ) / n) atTop (𝓝 1) at denominator
  have result := (unnormalized a).div denominator one_ne_zero
  rw [div_one] at result
  apply result.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [roundedMass]
  exact div_div_div_cancel_right₀ (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) _ _

#print axioms marginal_entropy_tendsto
#print axioms roundedMass_tendsto
end CsirmazAudit
