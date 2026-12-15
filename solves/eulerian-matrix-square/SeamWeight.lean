import SeamLogs

/-! Forward slopes of the logarithmic weight in equation (27) at n = 352. -/
namespace SeamWeight
open Real SeamLogs

noncomputable def W (r s : ℕ) (u : ℝ) :=
  352 * log ((r:ℝ)+1) + (352 - (r:ℝ)) * log ((s:ℝ)+1) - ((r:ℝ)+s)*u

noncomputable def L (r : ℕ) := log (((r:ℝ)+2)/((r:ℝ)+1))

lemma right (r s : ℕ) (u : ℝ) :
    W (r+1) s u - W r s u = 352*L r - log ((s:ℝ)+1) - u := by
  unfold W L
  rw [Real.log_div (by positivity) (by positivity)]
  push_cast
  rw [show (r:ℝ)+1+1 = r+2 by ring]
  ring

lemma up (r s : ℕ) (u : ℝ) :
    W r (s+1) u - W r s u = (352 - (r:ℝ))*L s - u := by
  unfold W L
  rw [Real.log_div (by positivity) (by positivity)]
  push_cast
  rw [show (s:ℝ)+1+1 = s+2 by ring]
  ring

lemma late (r : ℕ) (h : 9 ≤ r) : L r ≤ 0.1 := by
  have hr : (9:ℝ) ≤ r := by exact_mod_cast h
  apply (Real.log_le_sub_one_of_pos (by positivity : 0 < ((r:ℝ)+2)/((r:ℝ)+1))).trans
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

lemma early (r : ℕ) (h : r ≤ 7) : 0.1177 < L r := by
  have hr : (r:ℝ) ≤ 7 := by exact_mod_cast h
  apply ratio8.1.trans_le
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma atEight : 0.1053 < L 8 ∧ L 8 < 0.1054 := by
  simpa only [L, Nat.cast_ofNat, show (8:ℝ)+2=10 by norm_num,
    show (8:ℝ)+1=9 by norm_num] using ratio9

lemma reduceR (r s : ℕ) {u : ℝ} (lo : 36.5 ≤ u) (hr : 9 ≤ r) :
    W (r+1) s u < W r s u := by
  rw [← sub_neg, right]
  have l := Real.log_nonneg (show (1:ℝ) ≤ (s:ℝ)+1 by simp)
  linarith [late r hr]

lemma reduceS (r s : ℕ) {u : ℝ} (lo : 36.5 ≤ u) (hr : r ≤ 9) (hs : 9 ≤ s) :
    W r (s+1) u < W r s u := by
  rw [← sub_neg, up]
  have hr' : (r:ℝ) ≤ 9 := by exact_mod_cast hr
  nlinarith [mul_le_mul_of_nonneg_left (late s hs) (show (0:ℝ) ≤ 352-r by linarith),
    Nat.cast_nonneg (α:=ℝ) r]

lemma increaseR (r s : ℕ) {u : ℝ} (hi : u ≤ 39) (hr : r ≤ 7) (hs : s ≤ 9) :
    W r s u < W (r+1) s u := by
  rw [← sub_pos, right]
  have h : (s:ℝ) ≤ 9 := by exact_mod_cast hs
  have l := Real.log_le_log (show (0:ℝ) < (s:ℝ)+1 by positivity) (by linarith : (s:ℝ)+1 ≤ 10)
  linarith [sizes.2, early r hr]

lemma increaseS (r s : ℕ) {u : ℝ} (hi : u ≤ 39) (hr : r ≤ 9) (hs : s ≤ 7) :
    W r s u < W r (s+1) u := by
  rw [← sub_pos, up]
  have h : (r:ℝ) ≤ 9 := by exact_mod_cast hr
  nlinarith [mul_lt_mul_of_pos_left (early s hs) (show (0:ℝ) < 352-r by linarith)]

lemma nineR (s : ℕ) {u : ℝ} (lo : 36.5 ≤ u) (hs : 8 ≤ s) :
    W 9 s u < W 8 s u := by
  have h : (8:ℝ) ≤ s := by exact_mod_cast hs
  have l := Real.log_le_log (by norm_num : (0:ℝ) < 9) (show (9:ℝ) ≤ s+1 by linarith)
  have b := right 8 s u
  norm_num at b
  linarith [sizes.1, atEight.2]

lemma nineS {u : ℝ} (lo : 36.5 ≤ u) : W 8 9 u < W 8 8 u := by
  have b := up 8 8 u
  norm_num at b
  linarith [atEight.2]

lemma beatsEight {u : ℝ} (lo : u ≤ 36.2) : W 8 8 u < W 8 9 u := by
  have b := up 8 8 u
  norm_num at b
  linarith [atEight.1]

#print axioms right
#print axioms up
#print axioms beatsEight
end SeamWeight
