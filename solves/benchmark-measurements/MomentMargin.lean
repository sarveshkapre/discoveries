import TripleMoment

/-! Secant slack in the mark count and slack for occupancies above three. -/
namespace TripleMoment
noncomputable section

theorem singleton_gap (k : ℝ) (hk : 2 ≤ k) :
    line k 1 + 1/96 ≤ cost k 1 := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ k = 2+x := ⟨k-2, by linarith, by ring⟩
  have hp : (2:ℝ)+x ≠ 0 := by positivity
  norm_num [line,cost,b]
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

theorem many_gap (k : ℝ) (hk : 2 ≤ k) (j : ℕ) (hj : 4 ≤ j) :
    line k j + ((j:ℝ)-3)/96 ≤ cost k j := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ k = 2+x := ⟨k-2, by linarith, by ring⟩
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hp : (2:ℝ)+x ≠ 0 := by positivity
  have hj' : (0:ℝ) < 4+w := by positivity
  simp only [cost,line,b]
  rw [min_eq_right (by omega : 3 ≤ 4+w)]
  push_cast
  norm_num
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

def delta (j : ℕ) : ℝ :=
  if j=1 then 1/96 else if 4 ≤ j then ((j:ℝ)-3)/96 else 0

theorem count_slack (k : ℝ) (hk : 2 ≤ k) (j : ℕ) (hj : 1 ≤ j) :
    line k j + delta j ≤ cost k j := by
  unfold delta
  split
  · rename_i he
    subst j
    simpa using singleton_gap k hk
  · split
    · exact many_gap k hk j (by omega)
    · simpa using count_support k hk j hj

def singleLine (m : ℝ) : ℝ := (2-m)/2+(m-1)/3

theorem atom_slack (j : ℕ) (hj : 1 ≤ j) :
    singleLine ((j:ℝ)-1) + delta j ≤ 1/(j:ℝ) := by
  by_cases ht : j < 4
  · interval_cases j <;> norm_num [singleLine,delta]
  have hu : 4 ≤ j := by omega
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hu
  have hne : 4+w ≠ 1 := by omega
  simp [delta,hne,singleLine]
  field_simp
  nlinarith [sq_nonneg (w:ℝ)]

theorem atom_bonus (m : ℝ) (hu : m ≤ 2) :
    line 3 (1+m) + 4/81 ≤ singleLine m := by
  rw [three_branch]
  unfold singleLine
  linarith

private theorem increasing_after_three (u v : ℝ) (hu : 3 ≤ u) (hv : u ≤ v) :
    b u 2 ≤ b v 2 ∧ b u 3 ≤ b v 3 := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ u = 3+x := ⟨u-3,by linarith,by ring⟩
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ v = 3+x+y := ⟨v-(3+x),by linarith,by ring⟩
  constructor <;> apply sub_nonneg.mp <;> norm_num [b] <;>
    field_simp <;> ring_nf <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem line_increasing (k s m : ℝ) (hk : 3 ≤ k) (hs : k ≤ s) (hm : 1 ≤ m) (hu : m ≤ 2) :
    line k (1+m) ≤ line s (1+m) := by
  have h := increasing_after_three k s hk hs
  unfold line
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 (by linarith)) (by norm_num))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 (by linarith)) (by norm_num))

theorem off_support (k m : ℝ) (hk : 4 ≤ k) (hm : 1 ≤ m) (hu : m ≤ 2) :
    line 3 (1+m) + 1/400 ≤ line k (1+m) := by
  apply le_trans _ (line_increasing 4 k m (by norm_num) hk hm hu)
  norm_num [line,b]
  linarith

theorem large_slack (k m : ℝ) (hk : 41 ≤ k) (hm : 1 ≤ m) (hu : m ≤ 2) :
    line 3 (1+m) + 1/400 + 5/158 ≤ line k (1+m) := by
  apply le_trans _ (line_increasing 41 k m (by norm_num) hk hm hu)
  norm_num [line,b]
  linarith

theorem pay_tail (k : ℕ) :
    158*((k:ℝ)-40) ≤ k*((k:ℝ)-1) := by
  rcases le_or_gt k 79 with h|h
  · have h' : (k:ℝ) ≤ 79 := by exact_mod_cast h
    nlinarith [mul_nonneg (show 0 ≤ 79-(k:ℝ) by linarith) (show 0 ≤ 80-(k:ℝ) by linarith)]
  · have h' : (80:ℝ) ≤ k := by exact_mod_cast (by omega : 80 ≤ k)
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-79 by linarith) (show 0 ≤ (k:ℝ)-80 by linarith)]

end
end TripleMoment
#print axioms TripleMoment.count_slack
#print axioms TripleMoment.atom_slack
#print axioms TripleMoment.off_support
#print axioms TripleMoment.large_slack
#print axioms TripleMoment.pay_tail
