import Ranked.Visits
import Ranked.Tips

/-!
# A uniform bound for the finite sample

A forbidden event consists of a heavy address missing from one
host. There are L times 20^(r l) possible addresses. We use a
union bound, without conditioning on which ones pass all tests.
-/

noncomputable section
open MeasureTheory Real Finset
namespace Ranked

variable {Ω : Type*}

def miss (Z : Array Ω) (F : Rays Ω) (a : Host) (v : Address) (n : ℕ) (t : ℝ) :=
  {ω | t ≤ weight Z a v ω ∧ v ∉ occupiedSet F a n ω}

def anyMiss (Z : Array Ω) (F : Rays Ω) (r L l n : ℕ) (t : ℝ) :=
  ⋃ a : Host, ⋃ v ∈ front r L l, miss Z F a v n t

def fee (r L l n : ℕ) (t : ℝ) : ℝ :=
  2 * (L * width r ^ l) * (2 ^ (1+r*l) * exp (-t/2)^n)

namespace Splits
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Row}
    {Z : Array Ω} {F : Rays Ω} (A : Splits μ ν Z) (R : Routing μ Z F)
include A R

theorem miss_one (a : Host) (v : Address) (n : ℕ) (t : ℝ) :
    μ.real (miss Z F a v n t) ≤ 2^v.length * exp (-t/2)^n := by
  have m := (score_meas Z F a v t n).mono (A.full_history R _ _) le_rfl
  have i := bounded m 1 (μ := μ) (Filter.Eventually.of_forall (score_mem _ _ _ _ _ _))
  have e := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => (score_mem _ _ _ _ _ _ _).1) i ((1/2)^v.length)
  have sub : miss Z F a v n t ⊆ {ω | (1/2)^v.length ≤ score Z F a v t n ω} := by
    rintro ω ⟨h, g⟩
    change (1/2)^v.length ≤ score Z F a v t n ω
    rw [score, if_pos h]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (le_of_not_gt fun b => g (occupied _ _ _ b))
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono sub)
    (show 0 ≤ (1/2:ℝ)^v.length by positivity)).trans (e.trans (A.average_score R _ _ _ _))
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
  exact h

theorem miss_all (r L l n : ℕ) (t : ℝ) :
    μ.real (anyMiss Z F r L l n t) ≤ fee r L l n t := by
  let b := 2^(1+r*l)*exp (-t/2)^n
  have host (a : Host) :
      μ.real (⋃ v ∈ front r L l, miss Z F a v n t) ≤ (L * width r ^ l) * b := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have h := sum_le_card_nsmul (front r L l) (fun v => μ.real (miss Z F a v n t)) b
      (fun v hv => by
        simpa only [front_length hv] using A.miss_one R a v n t)
    rwa [nsmul_eq_mul, front_size] at h
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have h := sum_le_sum (s := (univ : Finset Host)) fun a _ => host a
  simpa only [sum_const, card_univ, Host, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, fee, b, mul_assoc] using h

end Splits

/-- A deterministic comparison outside the bad events. -/
theorem covered {Z : Array Ω} {F : Rays Ω} {r d L l n : ℕ} {c : ℝ} (hc : 0 < c)
    {ω : Ω} (start : ∀ (i : Fin L) a, c ≤ weight Z a [i.val] ω)
    (h : ω ∉ anyMiss Z F r L l n (c * exp (-(d:ℝ))^l)) :
    attempts Z r d L l ω ≤ (common F n ω).card := by
  refine attempts_le hc start ?_
  intro u hu heavy
  have ok (a : Host) : u ∈ occupiedSet F a n ω := by
    by_contra g
    exact h (Set.mem_iUnion.mpr ⟨a, Set.mem_biUnion hu ⟨heavy a, g⟩⟩)
  exact mem_inter.mpr ⟨ok 0, ok 1⟩

end Ranked
