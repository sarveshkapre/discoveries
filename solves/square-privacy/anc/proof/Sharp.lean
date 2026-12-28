import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Optimal privacy for a two-level completion profile

`variance_le_product` extracts the endpoint obstruction from centered moments.
`sharp_reciprocal` proves the sharp reciprocal error bound and forces the bias.
`construction_bounds` checks both endpoints of the proposed construction.

The finite-field and probability arguments supplying the hypotheses are separate.
-/

namespace WeakPrivacy.Square

/-- The product of the two one-sided bounds dominates the second moment
of any centered finite population. -/
theorem variance_le_product {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) {a d v : ℝ} (hx : ∀ i, -d ≤ x i ∧ x i ≤ a)
    (hmean : ∑ i, x i = 0) (hvar : ∑ i, x i ^ 2 = Fintype.card ι * v) :
    v ≤ a * d := by
  have h : 0 ≤ ∑ i, (a * d + (a - d) * x i - x i ^ 2) := by
    refine Finset.sum_nonneg fun i _ => ?_
    obtain ⟨hl, hu⟩ := hx i
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.mul_sum, hmean, hvar, Finset.card_univ, nsmul_eq_mul, mul_zero, add_zero] at h
  exact le_of_mul_le_mul_left (sub_nonneg.mp h) (by exact_mod_cast Fintype.card_pos)

private lemma even_gap {r a : ℤ} (hr : Odd r) (ha : Even a) :
    (a : ℝ) ≤ r - 1 ∨ (r : ℝ) + 1 ≤ a := by
  have h : a ≤ r - 1 ∨ r + 1 ≤ a := by
    obtain ⟨i, hi⟩ := hr
    obtain ⟨j, hj⟩ := ha
    omega
  exact_mod_cast h

/-- If the limiting reciprocal error `w` meets the proposed target, it must
equal the target. Moreover the majority bias `m` and both integral deviations
`a` and `d` are forced. The two endpoint inequalities are cross-multiplied. -/
theorem sharp_reciprocal {r a d : ℤ} {w m : ℝ} (hr : 3 ≤ r) (ho : Odd r)
    (ha : Even a) (hd : Even d) (ha₀ : 0 < a) (hd₀ : 0 < d)
    (hm : 0 ≤ m) (hm' : m < 1)
    (hvar : (r : ℝ)^2 * (1 - m^2) ≤ a * (d : ℝ))
    (hpos : (w + m) * a ≤ (r : ℝ)^2 * (1 - m^2))
    (hneg : (w - m) * d ≤ (r : ℝ)^2 * (1 - m^2))
    (hw : (r : ℝ) - 1 + 1 / r ≤ w) :
    w = (r : ℝ) - 1 + 1 / r ∧ m = 1 / (r : ℝ) ∧ a = r - 1 ∧ d = r + 1 := by
  have hr₃ : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < r := by linarith
  have hi : 0 < 1 / (r : ℝ) := by positivity
  have hri := mul_one_div_cancel hr₀.ne'
  have hw₀ : 0 < w - m := by linarith
  have hda : w - m ≤ a := le_of_mul_le_mul_right (hneg.trans hvar) (by exact_mod_cast hd₀)
  have had : w + m ≤ d := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < a by exact_mod_cast ha₀)
    exact (hpos.trans hvar).trans_eq (mul_comm _ _)
  -- Even deviations cannot fall in the gap about the odd square root.
  have hu : (a : ℝ) ≤ r - 1 := by
    refine (even_gap ho ha).resolve_right fun h => ?_
    have he := mul_le_mul hw h (by linarith) (by linarith)
    nlinarith only [he, hpos, hri, hi, mul_nonneg hm (show (0 : ℝ) ≤ a by
      exact_mod_cast ha₀.le), sq_nonneg ((r : ℝ) * m)]
  have hl : (r : ℝ) + 1 ≤ d := (even_gap ho hd).resolve_left (by linarith)
  have hm₁ : 1 / (r : ℝ) ≤ m := by linarith
  -- The excess in the negative-endpoint constraint factors exactly.
  have hf : ((r : ℝ) * m - 1) * (r * m - 1 / r) +
      (w - (r - 1 + 1 / r)) * (r + 1) ≤ 0 := by
    have h := (mul_le_mul_of_nonneg_left hl hw₀.le).trans hneg
    nlinarith only [h, hri, congrArg (fun t : ℝ => t * m) hri]
  have hx : 0 ≤ (r : ℝ) * m - 1 := by
    linarith only [mul_le_mul_of_nonneg_left hm₁ hr₀.le, hri]
  have hy : 0 < (r : ℝ) * m - 1 / r := by
    nlinarith only [hx, hri, mul_le_mul_of_nonneg_right hr₃ hi.le]
  have hz : 0 < (r : ℝ) + 1 := by linarith
  have hw' : w = (r : ℝ) - 1 + 1 / r := by
    apply le_antisymm _ hw
    by_contra! h
    linarith only [hf, mul_nonneg hx hy.le, mul_pos (sub_pos.mpr h) hz]
  have hm'' : m = 1 / (r : ℝ) := by
    apply le_antisymm _ hm₁
    by_contra! h
    have ht : 0 < (r : ℝ) * m - 1 := by
      linarith only [hri, mul_lt_mul_of_pos_left h hr₀]
    linarith only [hf, mul_pos ht hy, mul_nonneg (sub_nonneg.mpr hw) hz.le]
  have ha' : (a : ℝ) = r - 1 := by linarith
  have hd' : (d : ℝ) = r + 1 := by
    apply le_antisymm _ hl
    apply le_of_mul_le_mul_left _ hw₀
    apply hneg.trans
    rw [hw', hm'']
    field_simp
    nlinarith
  exact ⟨hw', hm'', by exact_mod_cast ha', by exact_mod_cast hd'⟩

/-- Given the range of the global bias, the high endpoint is strictly
inside the bound. The low endpoint reaches equality only at the limit. -/
theorem construction_bounds {r t : ℝ} (hr : 3 ≤ r)
    (ht : (r^2 - r - 1) / r^3 ≤ t) (ht' : t ≤ 1 / r) :
    let w := r - 1 + 1 / r
    let hi := (2*r - 1) / r^2
    let lo := -1 / r^2
    w * (hi - t) < 1 - hi * t ∧ w * (t - lo) ≤ 1 - lo * t ∧
      (w * (t - lo) = 1 - lo * t ↔ t = 1 / r) := by
  intro w hi lo
  let s := (r^2 - r - 1) / r^3
  have hr₀ : 0 < r := by linarith
  have hw : 2 < w := by
    unfold w
    linarith [show 0 < 1 / r by positivity]
  have hhi : hi < 1 := by
    unfold hi
    field_simp
    nlinarith
  have hlo : -1 < lo := by
    unfold lo
    field_simp
    nlinarith
  have hgap : 0 < (r * (r - 2))^2 - 1 := by
    have h : 1 < r * (r - 2) := by nlinarith
    nlinarith
  have hs : 1 - hi * s - w * (hi - s) = ((r * (r - 2))^2 - 1) / r^5 := by
    unfold hi s w
    field_simp
    ring
  have hlow : 1 - lo * t - w * (t - lo) = (w + lo) * (1 / r - t) := by
    unfold lo w
    field_simp
    ring
  have hp : 0 < w + lo := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hgood : 0 < 1 - hi * s - w * (hi - s) := by
      rw [hs]
      positivity
    have hstep : 0 ≤ (w - hi) * (t - s) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr ht)
    linarith only [hgood, hstep]
  · linarith only [hlow, mul_nonneg hp.le (sub_nonneg.mpr ht')]
  · rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, hlow, mul_eq_zero,
      or_iff_right hp.ne', sub_eq_zero, eq_comm]

end WeakPrivacy.Square
