import Box

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

variable {r c u z d n k t : ℝ}

lemma judge {A B D L : ℝ} (h1 : A ≤ aa c u z) (h2 : 0 ≤ bb c u z)
    (h3 : bb c u z ≤ B) (h4 : D ≤ dd c z d) (ha : 0 < A)
    (ok : B^2 ≤ 4*A*D ∨ (2*A*L ≥ B ∧ 0 ≤ A*L^2-B*L+D ∧ L*|d| ≤ |z-u|)) :
    0 ≤ pocket c u z d := by
  let y := |z-u|
  let x := |d|
  have hy : 0 ≤ y := abs_nonneg _
  have hx : 0 ≤ x := abs_nonneg _
  have j : 0 ≤ A*y^2 - B*y*x + D*x^2 := by
    rcases ok with e|⟨f,g,l⟩
    · apply nonneg_of_mul_nonneg_right _ (show 0 < 4*A by positivity)
      linarith only [sq_nonneg (2*A*y-B*x),mul_nonneg (sub_nonneg.mpr e) (sq_nonneg x)]
    · have ll : 0 ≤ y-L*x := by exact sub_nonneg.mpr l
      linarith only [mul_nonneg ha.le (sq_nonneg (y-L*x)),mul_nonneg g (sq_nonneg x),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr f) ll) hx]
  have e : bb c u z * ((z-u)*d) ≤ B*(y*x) := by
    apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) h2)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h3 (mul_nonneg hy hx)
  unfold y x at j e
  rw [sq_abs,sq_abs] at j
  unfold pocket
  linarith only [j,e,mul_le_mul_of_nonneg_right h1 (sq_nonneg (z-u)),
    mul_le_mul_of_nonneg_right h4 (sq_nonneg d)]

lemma inside (o : Opt r c) (h : Top c u) (l : -6/100 ≤ z) (g : z ≤ 8/10)
    (hd : |d| ≤ 6/100) : 0 ≤ pocket c u z d := by
  have v := h.u1
  rcases le_total z (25/100) with e|em
  · obtain ⟨i,j,k,f⟩ := box o h (z:=z) (d:=d) (a:=-6/100) (b:=25/100) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) e hd
    apply judge (A:=104/100) (B:=245/100) (D:=349/100) (L:=0) (by linarith only [i]) j
      (by linarith only [k]) (by linarith only [f]) (by norm_num)
    left; norm_num
  rcases le_total z (45/100) with e|e25
  · obtain ⟨i,j,k,f⟩ := box o h (z:=z) (d:=d) (a:=25/100) (b:=45/100) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) e hd
    apply judge (A:=64/100) (B:=158/100) (D:=246/100) (L:=0) (by linarith only [i]) j
      (by linarith only [k]) (by linarith only [f]) (by norm_num)
    left; norm_num
  rcases le_total z (60/100) with e|e45
  · obtain ⟨i,j,k,f⟩ := box o h (z:=z) (d:=d) (a:=45/100) (b:=60/100) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) e hd
    apply judge (A:=39/100) (B:=106/100) (D:=133/100) (L:=0) (by linarith only [i]) j
      (by linarith only [k]) (by linarith only [f]) (by norm_num)
    left; norm_num
  rcases le_total z (70/100) with e|e60
  · obtain ⟨i,j,k,f⟩ := box o h (z:=z) (d:=d) (a:=60/100) (b:=70/100) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) e hd
    apply judge (A:=24/100) (B:=70/100) (D:=40/100) (L:=5) (by linarith only [i]) j
      (by linarith only [k]) (by linarith only [f]) (by norm_num)
    right; refine ⟨by norm_num,by norm_num,?_⟩; linarith [le_abs_self (z-u)]
  have e : z ≤ 80/100 := by linarith
  · obtain ⟨i,j,k,f⟩ := box o h (z:=z) (d:=d) (a:=70/100) (b:=80/100) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) e hd
    apply judge (A:=11/100) (B:=47/100) (D:=-67/100) (L:=7) (by linarith only [i]) j
      (by linarith only [k]) (by linarith only [f]) (by norm_num)
    right; refine ⟨by norm_num,by norm_num,?_⟩; linarith [le_abs_self (z-u)]

def amt (c u : ℝ) := 3*rate c u-2

lemma amt_lo (h : Top c u) : 2765/10000 ≤ amt c u := by
  unfold amt; linarith [h.rl]

lemma slope_id (h : Top c u) : 1-3*u+3*u^2-(5-16*c)*u^3 = 4*(4*amt c u-1) := by
  have e := h.root
  unfold slope at e
  unfold amt rate
  linear_combination (u-1)*e

lemma mid_id (h : Top c u) (z d : ℝ) :
    4*(near (amt c u) 1 (1+d) - base 1 (1+d) ((1+z)/2) - c*(z-d)^4) =
    pocket c u z d + 4*(4*amt c u-1)*(|d| + d) := by
  have a := slope_id h
  have b := top_id h 1 ((1+z)/2)
  unfold near pocket aa bb dd
  rw [show 1+d-1 = d by ring]
  unfold base amt at *
  linear_combination b + d*a

lemma middle (o : Opt r c) (h : Top c u) (hn : 0 < n)
    (hb : 10*t ≤ 9*n) (hx : k ≤ 2*t) (hk : |k-n| ≤ 6/100*n) :
    base n k t + c*(2*t-k)^4 ≤ near (amt c u) n k := by
  let z := (2*t-n)/n
  let d := (k-n)/n
  have ha : |d| ≤ 6/100 := by
    unfold d; rw [abs_div,abs_of_pos hn]; exact (div_le_iff₀ hn).mpr hk
  have hz : d ≤ z := div_le_div_of_nonneg_right (by linarith) hn.le
  have hu : z ≤ 8/10 := (div_le_iff₀ hn).mpr (by linarith)
  have v := inside o h (by linarith [(abs_le.mp ha).1] : -6/100 ≤ z) hu ha
  have b : 0 ≤ 4*(4*amt c u-1)*(|d|+d) := mul_nonneg (by linarith [amt_lo h])
    (by linarith [neg_le_abs d])
  have y : 0 ≤ near (amt c u) 1 (1+d) - base 1 (1+d) ((1+z)/2) - c*(z-d)^4 := by
    linarith only [v,b,mid_id h z d]
  have eq : near (amt c u) n k - (base n k t + c*(2*t-k)^4) =
      n^4*(near (amt c u) 1 (1+d)-base 1 (1+d) ((1+z)/2)-c*(z-d)^4) := by
    unfold near base
    rw [show 1+d-1=d by ring]
    unfold d z
    rw [abs_div,abs_of_pos hn]
    field_simp
    ring
  apply sub_nonneg.mp
  rw [eq]; positivity

end
end NestedCut.Unequal.Sharp
