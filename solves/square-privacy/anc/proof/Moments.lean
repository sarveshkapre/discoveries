import Sharp
import Mathlib.Data.Finset.Max

/-!
# From planar differences to the sharp endpoint bound

The finite group is the space of shifts. The kernel map `h` is twice the quadratic
map in the application. Only bijectivity of its nonzero differences is needed.
-/

namespace WeakPrivacy.Square

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Excess of signed completions over the total signed test count. -/
def excess (h : G → G) (f : G → ℤ) (u : G) : ℤ :=
  ∑ t, (f (u + h t) - f t)

private lemma excess_even (h : G → G) (f : G → ℤ)
    (hf : ∀ t, f t = 1 ∨ f t = -1) (u : G) : Even (excess h f u) := by
  have each : ∀ t, Even (f (u + h t) - f t) := by
    intro t
    rcases hf (u + h t) with ht|ht <;> rcases hf t with hs|hs <;>
      rw [ht, hs] <;> decide
  choose k hk using each
  exact ⟨∑ t, k t, by unfold excess; simp_rw [hk, sum_add_distrib]⟩

private lemma translate (g : G → ℝ) (a : G) :
    ∑ t, g (t + a) = ∑ t, g t :=
  Fintype.sum_equiv (Equiv.addRight a) _ g (fun _ => rfl)

private def corr (g : G → ℝ) (a : G) : ℝ := ∑ x, g x * g (x + a)

private lemma sum_corr (g : G → ℝ) (hg : ∑ t, g t = 0) : ∑ a, corr g a = 0 := by
  unfold corr
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  rw [← mul_sum, Fintype.sum_equiv (Equiv.addLeft x) (fun a => g (x + a))
    g (fun _ => rfl), hg, mul_zero]

/-- Centered correlation sums vanish off the diagonal by the permutation property. -/
theorem planar_square_sum (h : G → G)
    (hh : ∀ a, a ≠ 0 → Function.Bijective (fun t => h (t + a) - h t))
    (g : G → ℝ) (hg : ∑ t, g t = 0) :
    ∑ u, (∑ t, g (u + h t)) ^ 2 = Fintype.card G * ∑ x, g x ^ 2 := by
  classical
  have expand (u : G) : (∑ t, g (u + h t)) ^ 2 =
      ∑ t, ∑ a, g (u + h t) * g (u + h (t + a)) := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum, Fintype.sum_equiv (Equiv.addLeft t)
      (fun a => g (u + h (t + a))) (fun s => g (u + h s)) (fun _ => rfl)]
  have shift (t a : G) : ∑ u, g (u + h t) * g (u + h (t + a)) =
      corr g (h (t + a) - h t) := by
    unfold corr
    refine Fintype.sum_equiv (Equiv.addRight (h t)) _ _ fun u => ?_
    change _ = g (u + h t) * g (u + h t + (h (t + a) - h t))
    rw [add_assoc, add_comm (h t), sub_add_cancel]
  have diag (a : G) : ∑ t, corr g (h (t + a) - h t) =
      if a = 0 then (Fintype.card G : ℝ) * ∑ x, g x ^ 2 else 0 := by
    by_cases ha : a = 0
    · subst a
      simp [corr, sq, nsmul_eq_mul]
    · rw [ite_eq_right ha, Fintype.sum_bijective _ (hh a ha) _ (corr g) (fun _ => rfl)]
      exact sum_corr g hg
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ = ∑ t, ∑ a, corr g (h (t + a) - h t) := by
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ => shift t a
    _ = _ := by rw [sum_comm]; simp_rw [diag]; simp

/-- Exact centered moments for an arbitrary binary rule. -/
theorem excess_moments (h : G → G)
    (hh : ∀ a, a ≠ 0 → Function.Bijective (fun t => h (t + a) - h t))
    (f : G → ℤ) (hf : ∀ t, f t = 1 ∨ f t = -1) {m : ℝ}
    (hm : ∑ t, (f t : ℝ) = Fintype.card G * m) :
    ∑ u, (excess h f u : ℝ) = 0 ∧
      ∑ u, (excess h f u : ℝ)^2 = Fintype.card G * (Fintype.card G * (1 - m^2)) := by
  let g (x : G) := (f x : ℝ) - m
  have hg : ∑ x, g x = 0 := by
    simp [g, sum_sub_distrib, hm, nsmul_eq_mul]
  have he (u : G) : (excess h f u : ℝ) = ∑ t, g (u + h t) := by
    unfold excess g
    push_cast
    rw [sum_sub_distrib, sum_sub_distrib, hm, sum_const, card_univ, nsmul_eq_mul]
  have hs (x : G) : g x ^ 2 = (1 + m^2) - 2*m*(f x : ℝ) := by
    unfold g
    rcases hf x with h|h <;> rw [h] <;> push_cast <;> ring
  simp_rw [he]
  constructor
  · rw [sum_comm]
    exact sum_eq_zero fun t _ => (translate g (h t)).trans hg
  · rw [planar_square_sum h hh g hg]
    simp_rw [hs]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hm]
    ring

/-- For every binary test of a planar difference kernel on a square-order
group, meeting the target at the limiting global bias forces the optimal
reciprocal error and the bias. The hypothesis `hlim` uses the unnormalized
local signed count to avoid division. Choose the larger test class positive. -/
theorem optimal_profile (h : G → G)
    (hh : ∀ a, a ≠ 0 → Function.Bijective (fun t => h (t + a) - h t))
    (f : G → ℤ) (hf : ∀ t, f t = 1 ∨ f t = -1)
    {r : ℤ} (hr : 3 ≤ r) (ho : Odd r) (hcard : (Fintype.card G : ℤ) = r^2)
    {m w : ℝ} (hm : 0 ≤ m) (hm' : m < 1)
    (hmean : ∑ t, (f t : ℝ) = Fintype.card G * m)
    (hlim : ∀ u, let s := ∑ t, (f (u + h t) : ℝ)
                 w * |s - Fintype.card G * m| ≤ Fintype.card G - m * s)
    (hw : (r : ℝ) - 1 + 1 / r ≤ w) :
    w = (r : ℝ) - 1 + 1 / r ∧ m = 1 / (r : ℝ) := by
  classical
  obtain ⟨hzero,hsq⟩ := excess_moments h hh f hf hmean
  obtain ⟨u, -, hmax⟩ := exists_max_image univ (excess h f) univ_nonempty
  obtain ⟨v, -, hmin⟩ := exists_min_image univ (excess h f) univ_nonempty
  let a := excess h f u
  let d := -excess h f v
  have bounds (x : G) : -(d : ℝ) ≤ (excess h f x : ℝ) ∧ (excess h f x : ℝ) ≤ a := by
    simp only [d, Int.cast_neg, neg_neg, Int.cast_le]
    exact ⟨hmin x (mem_univ _), hmax x (mem_univ _)⟩
  have hc : (Fintype.card G : ℝ) = (r : ℝ)^2 := by exact_mod_cast hcard
  have hv := variance_le_product _ bounds hzero hsq
  rw [hc] at hv
  have hr₃ : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (a : ℝ) * d := lt_of_lt_of_le
    (mul_pos (by nlinarith) (by nlinarith)) hv
  have ha : (0 : ℝ) < a := by
    by_contra! hle
    have hlt : (d : ℝ) < 0 := by
      by_contra! hn
      exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg hle hn)
    have hu : 0 < ∑ x, (excess h f x : ℝ) :=
      sum_pos (fun x _ => lt_of_lt_of_le (neg_pos.mpr hlt) (bounds x).1) univ_nonempty
    exact hu.ne' hzero
  have hd : (0 : ℝ) < d := by
    by_contra! hn
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos ha.le hn)
  have cap (x : G) :
      w * |(excess h f x : ℝ)| + m * excess h f x ≤ (r : ℝ)^2 * (1 - m^2) := by
    have he : (excess h f x : ℝ) = ∑ t, (f (x + h t) : ℝ) - Fintype.card G * m := by
      unfold excess
      push_cast
      rw [sum_sub_distrib, hmean]
    rw [he, ← hc]
    have hlocal := hlim x
    dsimp only at hlocal
    linarith only [hlocal]
  have hu := cap u
  have hneg : (excess h f v : ℝ) = -d := by simp [d]
  have hv' := cap v
  change w * |(a : ℝ)| + m * a ≤ _ at hu
  rw [abs_of_pos ha] at hu
  rw [hneg, abs_neg, abs_of_pos hd] at hv'
  obtain ⟨he,hm₁,-⟩ := sharp_reciprocal hr ho (excess_even h f hf u)
    (excess_even h f hf v).neg (by exact_mod_cast ha) (by exact_mod_cast hd)
    hm hm' hv (by linarith only [hu]) (by linarith only [hv']) hw
  exact ⟨he,hm₁⟩

end WeakPrivacy.Square
