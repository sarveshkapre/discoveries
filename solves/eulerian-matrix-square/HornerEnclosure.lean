import Mathlib

/-! Error enclosure for both integer Horner recursions. Coefficients
    are listed by increasing degree. Scale by an integer before evaluation. -/
namespace HornerEnclosure

noncomputable def straight (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: p => a + x * straight x p

noncomputable def floorValue (x : ℝ) (s : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + s * ⌊x * floorValue x s p⌋

theorem enclosing (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) (s : ℤ) (unit : |(s:ℝ)| = 1)
    (p : List ℤ) : p ≠ [] →
    |straight (s*x) p - (floorValue x s p : ℝ)| < (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    intro _
    let y : ℝ := x * floorValue x s p
    have l : |y - (⌊y⌋:ℝ)| < 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one y]
    have h : |x * (straight (s*x) p - (floorValue x s p : ℝ))| ≤ (p.length:ℝ) := by
      rw [abs_mul,abs_of_nonneg lo]
      refine (mul_le_of_le_one_left (abs_nonneg _) hi).trans ?_
      by_cases z : p = []
      · simp [z,straight,floorValue]
      · exact (ih z).le
    rw [straight, floorValue, Int.cast_add, Int.cast_mul,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show (a:ℝ)+(s:ℝ)*x*straight (s*x) p -
         (a + (s:ℝ)*(⌊x * (floorValue x s p : ℝ)⌋:ℝ)) =
       s * (x * (straight (s*x) p - (floorValue x s p : ℝ)) + (y - (⌊y⌋:ℝ))) by
        unfold y; ring]
    rw [abs_mul,unit,one_mul]
    exact (abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt h l)

theorem directed (x : ℝ) (lo : 0 ≤ x)
    (p : List ℤ) : (floorValue x 1 p : ℝ) ≤ straight x p := by
  induction p with
  | nil => simp [straight,floorValue]
  | cons a p ih =>
    rw [straight,floorValue,one_mul,Int.cast_add]
    exact add_le_add_right ((Int.floor_le _).trans (mul_le_mul_of_nonneg_left ih lo)) _

theorem signed (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) (s : ℤ) (unit : |(s:ℝ)| = 1)
    (p : List ℤ) (hp : p ≠ []) (m : (p.length:ℝ) ≤ |(floorValue x s p : ℝ)|) :
    0 < straight (s*x) p * (floorValue x s p : ℝ) := by
  have e := abs_lt.mp (enclosing x lo hi s unit p hp)
  have pos : (0:ℝ) < p.length := by exact_mod_cast List.length_pos_of_ne_nil hp
  rw [abs_eq_max_neg] at m
  rcases le_max_iff.mp m with a|b
  · exact mul_pos (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) p.length])
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) p.length])

#print axioms enclosing
#print axioms directed
#print axioms signed
end HornerEnclosure
