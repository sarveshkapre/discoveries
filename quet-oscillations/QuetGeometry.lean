module

public import QuetClock

@[expose] public section

/-!
# Geometry of one shifted block
-/

namespace Quet
open Real Set
noncomputable section

structure Aligned (x : ℝ) (p j : ℕ) : Prop where
  ge : 1 ≤ x
  block : Block ⌊clock x⌋₊ p j

lemma aligned_exists {x : ℝ} (hx : 1 ≤ x) : ∃ p j, Aligned x p j := by
  have hn := Nat.le_floor (show ((1:ℕ):ℝ) ≤ clock x by simpa using clock_ge hx)
  obtain ⟨p,j,h⟩ := block_cover hn
  exact ⟨p,j,hx,h⟩

namespace Aligned
variable {x : ℝ} {p j : ℕ} (h : Aligned x p j)
include h

lemma one : (1:ℝ) ≤ p := h.block.one_le
lemma pos : (0:ℝ) < p := by linarith [h.one]
lemma nonneg : 0 ≤ x := by linarith [h.ge]
lemma sq : √x ^ 2 = x := Real.sq_sqrt h.nonneg
lemma ge_root : 1 ≤ √x := Real.one_le_sqrt.mpr h.ge
lemma fl : (⌊clock x⌋₊:ℝ) ≤ clock x := Nat.floor_le (clock_pos (by linarith [h.ge])).le
lemma upper : (p:ℝ) ≤ 6*√x :=
  h.block.root_index.trans (by linarith [Real.sqrt_le_sqrt h.fl,clock_sqrt h.ge])

lemma lower : √x ≤ 2*p := by
  have hh : (⌊clock x⌋₊:ℝ) ≤ 2*(p:ℝ)^2 := by exact_mod_cast h.block.size_upper
  nlinarith [h.sq,clock_lo x,Nat.lt_floor_add_one (clock x),h.one]

lemma lower_sq : (p:ℝ)^2 ≤ 24*x := by
  linarith only [h.block.index_sq,h.fl,clock_hi h.ge]

lemma area : |(p:ℝ)^2-4*x| ≤ 20*p*√p := by
  have hh := h.block.area_change
  have hl := le_mul_of_one_le_right h.pos.le (Real.one_le_sqrt.mpr h.one)
  have ht := Nat.lt_floor_add_one (clock x)
  have hu := h.fl
  have ec : clock x = 2*x + 2*√x/3 := rfl
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [ec,hh,hl,ht,hu,h.lower,h.one,Real.sqrt_nonneg x]

lemma root_delta : |root ⌊clock x⌋₊ - 2*√x| ≤ 2 := by
  have hx := h.ge_root
  have hv := h.sq
  have hh := Nat.lt_floor_add_one (clock x)
  have hi := h.fl
  have ec : clock x = 2*x + 2*√x/3 := rfl
  have hb : |root ⌊clock x⌋₊ ^ 2 - (2*√x)^2| ≤ 2*(root ⌊clock x⌋₊+2*√x) := by
    rw [abs_le]
    constructor <;> linarith only [ec,hh,hi,hv,hx,root_sq ⌊clock x⌋₊,root_nonneg ⌊clock x⌋₊]
  have hp : 0 < root ⌊clock x⌋₊+2*√x := by linarith [root_nonneg ⌊clock x⌋₊]
  rw [sq_sub_sq,abs_mul,abs_of_pos hp,mul_comm (root _ + _)] at hb
  exact le_of_mul_le_mul_right hb hp

lemma index_delta : |(p:ℝ)-2*√x| ≤ 9*√p :=
  (abs_sub_le _ (root ⌊clock x⌋₊) _).trans (by
    linarith only [h.block.index_error,h.root_delta,Real.one_le_sqrt.mpr h.one])

lemma index_delta_sqrt : |√p-√(2*√x)| ≤ 9 := by
  have hz := Real.sqrt_pos.mpr h.pos
  have hh : 0 < √p + √(2*√x) := by positivity
  apply le_of_mul_le_mul_right _ hh
  rw [mul_comm _ (√p+_),← abs_of_pos hh,← abs_mul,← sq_sub_sq,
    Real.sq_sqrt h.pos.le,Real.sq_sqrt (by positivity),abs_of_pos hh]
  linarith only [h.index_delta,Real.sqrt_nonneg (2*√x)]

lemma aligned_distance : |clock (√x) - p| ≤ 730*fourth p := by
  have he : coeff 0 * √(2*√x) = 2*√(√x)/3 := by
    rw [coeff, Real.sqrt_mul (by norm_num)]
    linear_combination (√(√x)/3) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ht := mul_le_mul leading_range.2 h.index_delta_sqrt (abs_nonneg _) one_pos.le
  have hh := h.block.motion
  have hg := h.root_delta
  rw [← abs_of_pos leading_range.1,← abs_mul] at ht
  rw [clock]
  rw [abs_le] at ht hh hg ⊢
  constructor <;> linarith only [he,ht,hh,hg,fourth_ge h.one]

lemma shifted_bound : clock (√x) ≤ 6*p := by linarith [clock_hi h.ge_root,h.lower]
lemma shifted_lower : (p:ℝ) ≤ 3 * clock (√x) := by linarith [clock_lo (√x),h.upper]

end Aligned
end
end Quet
