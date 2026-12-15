import BoxEnds

/-! The lower half of the rank sum has 0 ≤ x ≤ min(n,R) and y = n-x.
For n ≥ R, match x with R-x in the second minimum. -/
namespace RankBox
open Finset

def low (A B m : ℤ) (n x : ℕ) : ℤ :=
  min m (min (A+x) (B+n-x))

def rank (A B m : ℤ) (R S n : ℕ) : ℤ :=
  ∑ x ∈ range (min n R+1), (1 + low A B m n x + hi A B m R S n x)

lemma opp (A B m : ℤ) (R S n : ℕ) (h : n ≤ R) :
    rank A B m R S n = front A B m R S n := by
  have l : ∑ i ∈ range (n+1), lo A B m n i = ∑ i ∈ range (n+1), low A B m n i := by
    rw [← sum_range_reflect (low A B m n)]
    refine sum_congr rfl ?_
    intro i hi'
    have := mem_range.mp hi'
    unfold lo low
    congr 2 <;> omega
  unfold rank front
  rw [min_eq_left h, sum_add_distrib, sum_add_distrib, l]
  simp

lemma mid (A B m : ℤ) (R S n : ℕ) (h : R ≤ n) (h' : n ≤ R+S) :
    rank A B m R S n =
      ((R:ℤ)+1) + ∑ x ∈ range (R+1), (low A B m n x + low A B m (R+S-n) x) := by
  have l : ∑ x ∈ range (R+1), hi A B m R S n x =
      ∑ x ∈ range (R+1), low A B m (R+S-n) x := by
    rw [← sum_range_reflect (low A B m (R+S-n))]
    refine sum_congr rfl ?_
    intro i hi'
    have := mem_range.mp hi'
    unfold hi low
    congr 2 <;> omega
  unfold rank
  rw [min_eq_right h,sum_add_distrib,sum_add_distrib,l,sum_add_distrib]
  simp [add_assoc]

lemma balance (a b c m : ℤ) (h : b < c) :
    min m (min a b) + min m (min a c) ≤
    min m (min a (b+1)) + min m (min a (c-1)) := by
  exact exchange a b a c m (by omega) (by omega)

theorem lower_half (A B m : ℤ) (R S n : ℕ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hm : 0 ≤ m) (hs : R ≤ S) (ht : 2*n < R+S) :
    rank A B m R S n ≤ rank A B m R S (n+1) := by
  by_cases hh : n < R
  · rw [opp _ _ _ _ _ _ (by omega), opp _ _ _ _ _ (n+1) (by omega)]
    exact front_step A B m R S n ha hb hm hs hh
  rw [mid _ _ _ _ _ n (by omega) (by omega),mid _ _ _ _ _ (n+1) (by omega) (by omega)]
  apply add_le_add_right
  refine sum_le_sum ?_
  intro i _
  have h := balance (A+i) (B+n-i) (B+(R+S-n:ℕ)-i) m (by omega)
  unfold low
  convert h using 4 <;> omega

#print axioms lower_half
end RankBox
