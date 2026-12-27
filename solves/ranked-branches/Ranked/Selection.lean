import Ranked.Budget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Finding a profitable block

Suppose no height and common budget give enough surviving words.
The staircase then bounds the sum of squared discounted expectations
by a quadratic in the height. Independent subtrees give its exact
value, which grows exponentially.
-/

noncomputable section
open Real Filter MeasureTheory Finset
namespace Ranked

/-- The exponent of the lower bound. -/
def target : ℝ := 23/25

theorem target_pos : 0 < target := by norm_num [target]

theorem word_card (r : ℕ) : Fintype.card (Word r) = 20^r := by
  simp [Word, Width]

theorem cancel_budget (j : ℕ) :
    discount j ^ 2 * exp (target * (j+1:ℕ)) = exp target := by
  rw [discount, sq, ← exp_add, ← exp_add]
  congr 1
  push_cast
  unfold target order
  ring

theorem discarded (r : ℕ) :
    (20:ℝ)^r * (discount (10*r))^2 ≤ 1 := by
  have h : 20 ≤ (exp (10*order))^2 := by
    have e := add_one_le_exp (10*order)
    have f : 5 ≤ 10*order + 1 := by norm_num [order]
    nlinarith only [f.trans e]
  rw [discount]
  have e : exp (-((10*r:ℕ):ℝ)*order) = (exp (10*order)^r)⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg]
    congr 1
    push_cast
    ring
  rw [e]
  have v := pow_le_pow_left₀ (by norm_num) h r
  rw [← pow_mul, mul_comm 2, pow_mul] at v
  rw [inv_pow, ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr v

theorem outgrow {x : ℝ} (hx : 1 < x) :
    ∃ r : ℕ, 0 < r ∧ 2 + 2*((10*r:ℕ):ℝ)^2 * exp target < x^r := by
  let C := 2 + 200 * exp target
  have hc : 0 < C := by unfold C; positivity
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 2 hx
  obtain ⟨r, hr, e⟩ := ((eventually_ge_atTop 1).and
      (lim.eventually (gt_mem_nhds (inv_pos.mpr hc)))).exists
  have v : (r:ℝ)^2 / x^r < C⁻¹ := e
  have hx' : 0 < x := by linarith
  rw [← one_div, div_lt_div_iff₀ (by positivity) hc, one_mul] at v
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨r, hr, lt_of_le_of_lt ?_ v⟩
  unfold C
  push_cast
  nlinarith only [hr']

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Row}

/-- Expected number of common terminal addresses above the mass cutoff. -/
def mean (μ : Measure Ω) (Z : Array Ω) (r d : ℕ) :=
  ∑ w : Word r, (∫ ω, passes d (mass Z 0 [] (word w) ω) ∂μ)^2

namespace Splits
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Array Ω} (A : Splits μ ν Z)
include A

theorem price_bound (r H : ℕ)
    (small : ∀ d : ℕ, 0 < d → mean μ Z r d ≤ exp (target*d)) :
    gain ν ^ r ≤ 20^r * (2 * discount H ^ 2) + 2 * H^2 * exp target := by
  let q := fun (w : Word r) j =>
      discount j ^ 2 * (∫ ω, passes (j+1) (mass Z 0 [] (word w) ω) ∂μ)^2
  rw [← A.generation r]
  refine le_trans (b := ∑ w : Word r, (2*discount H^2 +
      2*H*∑ j ∈ range H, q w j)) ?_ ?_
  · exact sum_le_sum fun w _ => discounted_square (A.measurable_mass _ _ _)
      (A.bounds.mono fun _ h => ⟨(h _ _ _).1.le, (h _ _ _).2⟩) H
  rw [sum_add_distrib, sum_const, card_univ, word_card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_sum, sum_comm]
  apply add_le_add le_rfl
  have c (j : ℕ) : ∑ w : Word r, q w j ≤ exp target := by
    calc
      _ = discount j ^ 2 * mean μ Z r (j+1) := (mul_sum _ _ _).symm
      _ ≤ discount j ^ 2 * exp (target * (j+1:ℕ)) :=
        mul_le_mul_of_nonneg_left (small _ (by omega)) (sq_nonneg _)
      _ = _ := cancel_budget j
  have e := mul_le_mul_of_nonneg_left (sum_le_sum (s := range H) (fun j _ => c j))
    (show 0 ≤ (2:ℝ)*H by positivity)
  rw [sum_const, card_range, nsmul_eq_mul] at e
  exact e.trans (by ring_nf; exact le_rfl)

/-- Some finite height and budget suffice, even with just twenty ranks. -/
theorem profitable [IsProbabilityMeasure ν] :
    ∃ r d : ℕ, 0 < r ∧ 0 < d ∧ exp (target*d) < mean μ Z r d := by
  have h : 1 < gain ν := lt_trans (by norm_num) A.deletion.twenty
  obtain ⟨r, hr, e⟩ := outgrow h
  by_contra! hneg
  have p := A.price_bound r (10*r) fun d hd => hneg _ _ hr hd
  have q := discarded r
  push_cast at p e
  linarith only [e, p, q]

end Splits
end Ranked
