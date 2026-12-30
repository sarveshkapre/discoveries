module

public import QuetGeometry

@[expose] public section

/-!
# Variation on the square-root scale

A uniform half-power modulus controls the last, very concentrated mean.
The crude estimate on the interpolant can then be replaced by a much
smaller one when integrating the change of variable.
-/

namespace Quet
open Real Set
noncomputable section

def rate (u : ℝ) := lin u / u

@[simp] lemma rate_cast (n : ℕ) : rate (n:ℝ) = e n := by simp [rate,e]

lemma lin_diff {u v : ℝ} (hv : 1 ≤ v) (hv' : v ≤ u) :
    |lin u - lin v| ≤ 12*√u*(u-v) := by
  let r := ⌊u⌋₊+1
  have hv0 : 0 ≤ v := by linarith
  have hu : 1 ≤ u := by linarith
  have hu' : u ≤ (r:ℝ) := by
    unfold r
    push_cast
    exact (Nat.lt_floor_add_one u).le
  have hr : √(r:ℝ) ≤ 2*√u := by
    have hr' : (r:ℝ) ≤ u+1 := by
      unfold r
      push_cast
      exact add_le_add_left (Nat.floor_le (by linarith)) _
    nlinarith [Real.sqrt_nonneg u,Real.sq_sqrt (show 0 ≤ u by linarith),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r)]
  suffices |lin u - lin v| ≤ 6*√r*(u-v) from this.trans
    (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hv'))
  let k := ⌊u⌋₊
  have hk : k ≤ r := Nat.le_succ _
  have hku : (k:ℝ) ≤ u := Nat.floor_le (by linarith)
  rcases le_total v (k:ℝ) with h|h
  · have h1 := lin_distance hk (show 0 ≤ u by linarith) hu'
    have h2 := lin_distance hk hv0 (hv'.trans hu')
    rw [abs_of_nonneg (sub_nonneg.mpr hku)] at h1
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1,h2]
  have h1 : u ≤ (k:ℝ)+1 := (Nat.lt_floor_add_one _).le
  rw [lin_cell k ⟨hku,h1⟩,lin_cell k ⟨h,hv'.trans h1⟩,
    show remainder k + (u-k)*(remainder (k+1)-remainder k) -
      (remainder k + (v-k)*(remainder (k+1)-remainder k)) =
        (remainder (k+1)-remainder k)*(u-v) by ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr hv')]
  exact mul_le_mul_of_nonneg_right (remainder_step (show k < r from Nat.lt_succ_self _))
    (sub_nonneg.mpr hv')

lemma rate_mul {u : ℝ} (hu : 1 ≤ u) : rate u * u = lin u :=
  div_mul_cancel₀ _ (by linarith)

lemma rate_crude {u : ℝ} (hu : 1 ≤ u) : |rate u| ≤ 12*√u := by
  have hh := lin_diff (le_refl 1) hu
  have he := remainder_crude 1
  norm_num at he
  have hl : lin 1 = remainder 1 := by simpa only [Nat.cast_one] using lin_cast 1
  rw [hl] at hh
  apply le_of_mul_le_mul_right _ (show 0 < u by linarith)
  rw [← abs_of_pos (show 0 < u by linarith),← abs_mul,abs_of_pos (show 0 < u by linarith),
    rate_mul hu]
  rw [abs_le] at hh he ⊢
  constructor <;> linarith only [hh,he,Real.one_le_sqrt.mpr hu]

lemma rate_bound {u v : ℝ} (hv : 1 ≤ v) (h : v ≤ u) :
    |rate u - rate v| ≤ 48 * (√u - √v) := by
  have hu := hv.trans h
  have hr := (rate_crude hv).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))
  have hd : |rate u - rate v| * u ≤ 24*√u*(u-v) := by
    have hl := lin_diff hv h
    rw [abs_le] at hl
    have hz := mul_le_mul_of_nonneg_right (abs_le.mp hr).1 (sub_nonneg.mpr h)
    have hy := mul_le_mul_of_nonneg_right (abs_le.mp hr).2 (sub_nonneg.mpr h)
    rw [← rate_mul hu,← rate_mul hv] at hl
    rw [← abs_of_pos (show 0 < u by linarith),← abs_mul,abs_of_pos (show 0 < u by linarith),abs_le]
    constructor <;> linarith only [hl,hz,hy]
  have hh : u-v ≤ 2*√u*(√u-√v) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ u by linarith),Real.sq_sqrt (show 0 ≤ v by linarith),
      sq_nonneg (√u-√v)]
  apply le_of_mul_le_mul_right _ (show 0 < u by linarith)
  exact hd.trans ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 24*√u)).trans_eq
    (by linear_combination 48*(√u-√v)*Real.sq_sqrt (show 0 ≤ u by linarith)))

lemma rate_distance {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |rate u - rate v| ≤ 48*|√u-√v| := by
  rcases le_total u v with h|h
  · rw [abs_sub_comm,abs_sub_comm (√u),abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
    exact rate_bound hu h
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
  exact rate_bound hv h

lemma profile_bound {x y : ℝ} (hy : 1 ≤ y) (h : y ≤ x) :
    |profile x - profile y| ≤ 144*(√x-√y) := by
  have hx := hy.trans h
  have hs := Real.sqrt_le_sqrt h
  have ht : clock y ≤ clock x := by unfold clock; linarith
  have hh : √(clock x) - √(clock y) ≤ 3*(√x-√y) := by
    have h0 : 0 < √(clock x)+√(clock y) := by
      linarith [Real.one_le_sqrt.mpr (clock_ge hx),Real.sqrt_nonneg (clock y)]
    apply le_of_mul_le_mul_right _ h0
    have hu : √x ≤ √(clock x) := Real.sqrt_le_sqrt (by linarith [clock_lo x])
    have hv : √y ≤ √(clock y) := Real.sqrt_le_sqrt (by linarith [clock_lo y])
    have hw := mul_le_mul_of_nonneg_left (add_le_add hu hv) (sub_nonneg.mpr hs)
    have hz := mul_le_mul_of_nonneg_left (add_le_add (Real.one_le_sqrt.mpr hx)
      (Real.one_le_sqrt.mpr hy)) (sub_nonneg.mpr hs)
    have h1 := Real.sq_sqrt (clock_pos (by linarith : 0 < x)).le
    have h2 := Real.sq_sqrt (clock_pos (by linarith : 0 < y)).le
    have h3 := Real.sq_sqrt (show 0 ≤ x by linarith)
    have h4 := Real.sq_sqrt (show 0 ≤ y by linarith)
    have ex : clock x = 2*x + 2*√x/3 := rfl
    have ey : clock y = 2*y + 2*√y/3 := rfl
    linarith only [hw,hz,h1,h2,h3,h4,ex,ey,hs]
  exact (rate_bound (clock_ge hy) ht).trans (by linarith only [hh])

lemma rate_floor {u : ℝ} (hu : 1 ≤ u) :
    |rate u - e ⌊u⌋₊| * √⌊u⌋₊ ≤ 48 := by
  have h1 : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast (Nat.le_floor (by simpa using hu) : 1 ≤ ⌊u⌋₊)
  have hf := Nat.floor_le (show 0 ≤ u by linarith)
  have hh := rate_bound h1 hf
  rw [rate_cast] at hh
  have ht : (√u-√(⌊u⌋₊:ℝ))*√(⌊u⌋₊:ℝ) ≤ 1 := by
    have hz := mul_le_mul_of_nonneg_left (Real.sqrt_nonneg u)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt hf))
    linarith only [Nat.lt_floor_add_one u,hz,Real.sq_sqrt (show 0 ≤ u by linarith),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) ⌊u⌋₊)]
  linarith only [ht,mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (⌊u⌋₊:ℝ))]

def coef (C : ℝ) := 4*C+48

lemma Envelope.coef_pos {C : ℝ} (h : Envelope C) : 0 < coef C := by
  unfold coef
  linarith [h.one]

lemma Envelope.rate_growth {C u : ℝ} (h : Envelope C) (hu : 1 ≤ u) :
    |rate u| ≤ coef C * √(√u) := by
  have hn := (Nat.le_floor (by simpa using hu) : 1 ≤ ⌊u⌋₊)
  have hf := Nat.floor_le (show 0 ≤ u by linarith)
  have h1 : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast hn
  have ha := (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr h1)).trans
    (rate_floor hu)
  have hj := (h.bound _ hn).trans (mul_le_mul_of_nonneg_left (scale_small h1) h.pos.le)
  have hi : fourth ⌊u⌋₊ ≤ √(√u) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hf)
  have hh := mul_le_mul_of_nonneg_left hi h.pos.le
  have ht := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hu)
  unfold coef
  rw [abs_le] at ha hj ⊢
  constructor <;> linarith only [ha,hj,ht,hh]

namespace Aligned
variable {p j : ℕ} {x C : ℝ} (h : Aligned x p j)
include h

lemma estimate (hc : Envelope C) {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ √x) :
    |profile t| ≤ 2 * coef C * fourth p := by
  have hh : √(√(clock t)) ≤ 2*fourth p := by
    have hy := (clock_hi ht).trans (by linarith [h.lower] : 3*t ≤ 6*p)
    have hz : √(clock t) ≤ 4*√p := by
      nlinarith [Real.sqrt_nonneg (p:ℝ), Real.sq_sqrt h.pos.le,
        Real.sq_sqrt (clock_pos (by linarith : 0 < t)).le,h.pos]
    nlinarith [Real.sq_sqrt (Real.sqrt_nonneg (clock t)),fourth_sq p,fourth_pos p,
      Real.sqrt_nonneg (p:ℝ)]
  exact (hc.rate_growth (clock_ge ht)).trans (by
    linarith only [mul_le_mul_of_nonneg_left hh hc.coef_pos.le])

lemma initial_error : |profile x - e ⌊clock x⌋₊| * fourth p ≤ 48 := by
  have hs : fourth p ≤ √(⌊clock x⌋₊:ℝ) := by
    have hh : fourth p ≤ √p := by nlinarith [fourth_sq p,fourth_ge h.one]
    exact hh.trans (Real.sqrt_le_sqrt (by exact_mod_cast h.block.p_le_n))
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (rate_floor (clock_ge h.ge))

lemma parent_error : |profile (√x) - e p| * fourth p ≤ 35040 := by
  have hp := h.one
  have ht := clock_ge h.ge_root
  have he : |√(clock (√x)) - √p| * √p ≤ 730 * fourth p := by
    have hh : |√(clock (√x)) - √p| * √p ≤
        |√(clock (√x)) - √p| * (√(clock (√x))+√p) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)
    refine hh.trans ?_
    rw [← abs_of_nonneg (by positivity : 0 ≤ √(clock (√x))+√p),← abs_mul,
      mul_comm (_-_) (_+_),← sq_sub_sq,Real.sq_sqrt (by linarith),Real.sq_sqrt h.pos.le]
    exact h.aligned_distance
  have hu := rate_distance ht hp
  rw [rate_cast] at hu
  apply le_of_mul_le_mul_right _ (show 0 < fourth p by linarith [fourth_ge hp])
  rw [mul_assoc,← _root_.sq,fourth_sq]
  change |rate (clock (√x)) - e p| * √p ≤ _
  linarith only [he,mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg (p:ℝ))]

end Aligned

end
end Quet
