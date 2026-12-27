import Ranked.Certificate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# What size-biased deletion tells us about one rank

Ranks start at zero in the code. Draw an atom proportionally to its
mass. Its size U is uniform. The ranked vector of remaining masses
after division by 1-U is independent of U and has the original law.

Given that remaining vector w, the deleted atom has rank i when
wᵢ/(1+wᵢ) < U ≤ wᵢ₋₁/(1+wᵢ₋₁), up to null endpoints. At rank
zero the upper endpoint is one. We only need these one-rank marginals.
-/

noncomputable section
open Real MeasureTheory Set
namespace Ranked

abbrev Row := ℕ → ℝ

def upper : ℕ → Row → ℝ
  | 0, _ => 1
  | i+1, w => contract (w i)

/-- A one-rank formulation of the deletion identity. No independence
between the components of one split is assumed. -/
structure Deletion (ν : Measure Row) : Prop where
  support : ∀ᵐ w ∂ν, ∀ i, 0 < w i ∧ w i ≤ 1
  decreasing : ∀ᵐ w ∂ν, Antitone w
  pick : ∀ (i : ℕ) (g : ℝ → ℝ), Measurable g → IntervalIntegrable g volume 0 1 →
    (∫ w, w i * g (w i) ∂ν) = ∫ w, (∫ x in contract (w i)..upper i w, g x) ∂ν

def density (x : ℝ) := x^(order-1) * (order*Q x + x*slope x)

theorem mul_density {x : ℝ} (hx : 0 < x) : x*density x = response x := by
  rw [density, ← mul_assoc, mul_comm x, ← Real.rpow_add_one hx.ne', sub_add_cancel]
  rfl

theorem integral_density {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    (∫ x in a..b, density x) = test b - test a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
  · apply Continuous.continuousOn
    exact (continuous_rpow_const order_pos.le).mul (by unfold Q; fun_prop)
  · intro x hx
    have p := ha.trans_lt hx.1
    rw [show density x = response x / x by
      rw [← mul_density p, mul_div_cancel_left₀ _ p.ne']]
    exact derivative p
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (show -1 < order-1 by linarith [order_pos])).mul_continuousOn (by
        unfold Q slope
        fun_prop)

theorem test_range {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : test x ∈ Icc (0:ℝ) 2 := by
  have hp := (Q_pos h).le
  have le : Q x ≤ 2 := by unfold Q; nlinarith [h.2, sq_nonneg x]
  exact ⟨mul_nonneg (rpow_nonneg h.1 _) hp,
    (mul_le_of_le_one_left hp (rpow_le_one h.1 h.2 order_pos.le)).trans le⟩

theorem contract_mono : MonotoneOn contract (Ici 0) := by
  intro x hx y hy h
  have x0 : 0 ≤ x := hx
  have y0 : 0 ≤ y := hy
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

/-- The i-th moment of one ranked split. -/
def coeff (ν : Measure Row) (i : ℕ) : ℝ := ∫ w, (w i)^order ∂ν

/-- The boundary term carried from rank i to rank i+1. -/
def edge (ν : Measure Row) (i : ℕ) : ℝ := ∫ w, test (upper i w) ∂ν

namespace Deletion
variable {ν : Measure Row} (D : Deletion ν) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
include D in
theorem upper_mem (i : ℕ) : ∀ᵐ w ∂ν, upper i w ∈ Icc (0:ℝ) 1 := by
  cases i with
  | zero => exact ae_of_all _ fun _ => ⟨zero_le_one, le_rfl⟩
  | succ i =>
    filter_upwards [D.support] with w h
    have p := contract_mem (h i).1.le
    exact ⟨p.1, p.2.le⟩

include D in
theorem edge_integrable (i : ℕ) : Integrable (fun w => test (upper i w)) ν := by
  have hm : Measurable (upper i) := by
    cases i with
    | zero => exact measurable_const
    | succ i =>
      change Measurable (fun w : Row => w i / (1+w i))
      fun_prop
  exact (integrable_const (μ := ν) (2:ℝ)).mono_nonneg
    (by have := order_pos.le; unfold test Q; fun_prop)
    ((D.upper_mem i).mono fun _ h => (test_range h).1)
    ((D.upper_mem i).mono fun _ h => (test_range h).2)

include D in
theorem edge_le (i : ℕ) : edge ν i ≤ 2 := by
  have h := integral_mono_ae (D.edge_integrable i) (integrable_const 2)
    ((D.upper_mem i).mono fun _ h => (test_range h).2)
  simpa only [edge, integral_const, probReal_univ, one_smul] using h

include D in
theorem coeff_integrable (i : ℕ) : Integrable (fun w => (w i)^order) ν :=
  (integrable_const (μ := ν) (1:ℝ)).mono_nonneg
    (((continuous_rpow_const order_pos.le).measurable.comp
      (measurable_pi_apply i)).aestronglyMeasurable)
    (D.support.mono fun _ h => rpow_nonneg (h i).1.le _)
    (D.support.mono fun _ h => rpow_le_one (h i).1.le (h i).2 order_pos.le)

include D in
/-- Applying the deletion formula to the derivative of the test
function leaves only its values at consecutive endpoints. -/
theorem identity (i : ℕ) :
    (∫ w, response (w i) ∂ν) = edge ν i - edge ν (i+1) := by
  have im : IntervalIntegrable density volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (show -1 < order-1 by linarith [order_pos])).mul_continuousOn (by unfold Q slope; fun_prop)
  have hm : Measurable density := by
    unfold density Q slope
    fun_prop
  rw [edge, edge, ← integral_sub (D.edge_integrable i) (D.edge_integrable (i+1))]
  refine (integral_congr_ae (f := fun w : Row => response (w i))
    (g := fun w => w i * density (w i)) ?_).trans ((D.pick i density hm im).trans ?_)
  · filter_upwards [D.support] with w h
    exact (mul_density (h i).1).symm
  · apply integral_congr_ae
    filter_upwards [D.support, D.decreasing] with w h decr
    apply integral_density (contract_mem (h i).1.le).1
    cases i with
    | zero => exact (contract_mem (h 0).1.le).2.le
    | succ i => exact contract_mono (h (i+1)).1.le (h i).1.le (decr (Nat.le_succ _))

include D in
/-- A single linear inequality per rank. -/
theorem rank_le (i : ℕ) : edge ν i - ratio * edge ν (i+1) ≤ coeff ν i := by
  have le : (∫ w, response (w i) ∂ν) ≤
      ∫ w, (w i)^order - (1-ratio)*test (upper (i+1) w) ∂ν := by
    have hc : Continuous response := by
      have := order_pos.le
      unfold response Q slope
      fun_prop
    have ir : Integrable (fun w => response (w i)) ν := by
      obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0:ℝ) 1) hc.continuousOn
      refine (integrable_const (μ := ν) b).mono
        (hc.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable ?_
      filter_upwards [D.support] with w h
      exact (hb _ ⟨(h i).1.le, (h i).2⟩).trans (le_abs_self _)
    apply integral_mono_ae ir ((D.coeff_integrable i).sub
      ((D.edge_integrable (i+1)).const_mul _))
    filter_upwards [D.support] with w h
    exact le_sub_iff_add_le.mpr (certificate ⟨(h i).1.le, (h i).2⟩)
  rw [D.identity, integral_sub (D.coeff_integrable i) ((D.edge_integrable (i+1)).const_mul _),
    integral_const_mul] at le
  unfold edge coeff at *
  linarith only [le]

end Deletion
end Ranked
