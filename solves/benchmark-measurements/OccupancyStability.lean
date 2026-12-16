import MomentMargin

/-! Mark-law averaging, retention of the large-occupancy slack, and
deterministic estimates used to pass from a pair of labels to a whole map. -/
namespace TripleMoment
open Finset
noncomputable section

theorem conditional_line {I : Type} [Fintype I] (j : I → ℕ) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hj : ∀ i, 1 ≤ j i) (sp : ∑ i, p i = 1)
    (k : ℝ) (hk : 2 ≤ k) :
    line k (∑ i, p i * (j i : ℝ)) + ∑ i, p i * delta (j i) ≤
      ∑ i, p i * cost k (j i) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (count_slack k hk _ (hj i)) (hp i)
  simp_rw [mul_add,sum_add_distrib] at h
  suffices ha : (∑ i, p i * line k (j i)) = line k (∑ i, p i * (j i : ℝ)) by rwa [ha] at h
  have hl (x y : ℝ) : x * line k y =
      x * line k 0 + x * y * (line k 1 - line k 0) := by unfold line; ring
  rw [sum_congr (s₁ := univ) rfl (fun i _ => hl (p i) (j i)),sum_add_distrib,
    ← sum_mul,← sum_mul,sp]
  unfold line
  ring

theorem component_identity (k : ℝ) (hk : 2 ≤ k) (r : ℕ) (hr : 1 ≤ r) :
    1 - (1-1/k)^r/(k-1) = b k r := by
  have h : 0 < k-1 := by linarith
  have hn : 0 < k := by linarith
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 1-1/k = (k-1)/k by field_simp,div_pow]
  unfold b
  rw [Nat.add_comm 1 w,Nat.add_sub_cancel,pow_succ]
  field_simp

theorem pay_and_retain (k : ℕ) (hk : 4 ≤ k) (m : ℝ) (hm : 1 ≤ m) (hu : m ≤ 2) :
    k*((k:ℝ)-1)*(line 3 (1+m)+1/400) + 5 * max ((k:ℝ)-40) 0 ≤
      k*((k:ℝ)-1)*line k (1+m) := by
  have hkr : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 ≤ k*((k:ℝ)-1) := by nlinarith
  rcases le_or_gt k 40 with h|h
  · have hw : (k:ℝ) ≤ 40 := by exact_mod_cast h
    rw [max_eq_right (by linarith : (k:ℝ)-40 ≤ 0),mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (off_support _ _ hkr hm hu) hpos
  · have hw : (41:ℝ) ≤ k := by exact_mod_cast (by omega : 41 ≤ k)
    rw [max_eq_left (by linarith : 0 ≤ (k:ℝ)-40)]
    linarith only [pay_tail k, mul_le_mul_of_nonneg_left (large_slack _ _ hw hm hu) hpos]

theorem amgm_pair (x y : ℝ) (h : 1/36 ≤ (x-y)^2) :
    1/72 ≤ (x^2+y^2)/2-x*y := by linarith

theorem amgm_three (x y z : ℝ) (h : 1/36 ≤ (x-y)^2) (s : 1/2 ≤ x+y+z) :
    1/432 ≤ (x^3+y^3+z^3)/3-x*y*z := by
  have sqs : 1/36 ≤ (x-y)^2+(y-z)^2+(z-x)^2 := by
    linarith only [sq_nonneg (y-z),sq_nonneg (z-x),h]
  have aux := mul_le_mul s sqs (by norm_num) (by linarith : 0 ≤ x+y+z)
  linarith only [aux]

theorem purity (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (ht : x+y+z+w = 1) :
    1-max x (max y z) ≤ 2*w+2*(x*y+x*z+y*z) := by
  set a := max x (max y z)
  have ax : x ≤ a := le_max_left _ _
  have ay : y ≤ a := le_trans (le_max_left _ _) (le_max_right _ _)
  have az : z ≤ a := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsum : x^2+y^2+z^2 ≤ a := by
    have t : (x+y+z)*a ≤ a := by nlinarith
    linarith only [t,mul_le_mul_of_nonneg_right ax hx, mul_le_mul_of_nonneg_right ay hy,
      mul_le_mul_of_nonneg_right az hz]
  have hp : (x+y+z)^2 = (1-w)^2 := by rw [show x+y+z = 1-w by linarith]
  linarith only [hp,hsum,sq_nonneg w]

theorem affine_defect (k n : ℕ) (hk : 1 ≤ k) :
    |(if n = 0 then (1:ℝ) else 0) - (1-1/(k:ℝ)) + ((n:ℝ)-1)/k| ≤
      if n = k then 0 else (n:ℝ) := by
  have he : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  by_cases h : n=0
  · subst n
    simp [show 0 ≠ k by omega]
    field_simp
    ring_nf
  by_cases eq : n=k
  · subst n
    simp [h]
    field_simp
    ring_nf
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  simp only [h,eq,↓reduceIte,abs_le]
  constructor <;> field_simp <;> nlinarith

end
end TripleMoment
#print axioms TripleMoment.conditional_line
#print axioms TripleMoment.component_identity
#print axioms TripleMoment.pay_and_retain
#print axioms TripleMoment.amgm_pair
#print axioms TripleMoment.amgm_three
#print axioms TripleMoment.purity
#print axioms TripleMoment.affine_defect
