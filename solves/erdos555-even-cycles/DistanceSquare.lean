import Mathlib

/-! The short proof for four-cycles works on any abelian group. -/
namespace DistanceSquare
variable {G C : Type*} [AddCommGroup G]

def Square (c : G → C) (a b u v : G) : Prop :=
  a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ u ≠ v ∧
  c (b-a) = c (u-b) ∧ c (u-b) = c (v-u) ∧ c (v-u) = c (a-v)

theorem rectangle (c : G → C) (symmetric : ∀ x, c (-x) = c x) {x y : G}
    (xx : x ≠ 0) (yy : y ≠ 0) (diff : x ≠ y) (op : x ≠ -y) (eq : c x = c y) :
    Square c 0 x (x+y) y := by
  have nz : x+y ≠ 0 := fun h => op (eq_neg_of_add_eq_zero_left h)
  have sub : y - (x+y) = -x := by abel
  have h : x ≠ x+y := fun e => yy (add_left_cancel (by simpa using e.symm : x+y=x+0))
  have i : x+y ≠ y := fun e => xx (add_right_cancel (by simpa using e : x+y=0+y))
  refine ⟨xx.symm,nz.symm,yy.symm,h,diff,i,?_⟩
  rw [sub_zero, add_sub_cancel_left, sub, zero_sub, symmetric, symmetric]
  exact ⟨eq,eq.symm,eq⟩

theorem step_four (c : G → C) {x : G} (h : addOrderOf x = 4) :
    Square c 0 x (2 • x) (3 • x) := by
  have neq (a b : ℕ) (hab : a < b) (hb : b < 4) : a • x ≠ b • x := by
    intro he
    have z : (b-a) • x = 0 := by
      suffices (b-a) • x + a • x = 0 + a • x from add_right_cancel this
      rw [← add_smul,Nat.sub_add_cancel (Nat.le_of_lt hab),zero_add,he]
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr z
    rw [h] at hd
    omega
  have one : (4:ℕ) • x = 0 := h ▸ addOrderOf_nsmul_eq_zero x
  have u : 2 • x - x = x := by rw [two_nsmul]; abel
  have v : 3 • x - 2 • x = x := by rw [show 3 = Nat.succ 2 by rfl,succ_nsmul]; abel
  have w : 0 - 3 • x = x := by
    have e : 3 • x + x = 0 := by rw [← succ_nsmul]; exact one
    rw [sub_eq_iff_eq_add,add_comm, e]
  unfold Square
  simp only [sub_zero,u,v,w,and_true]
  simpa only [zero_smul,one_smul] using
    And.intro (neq 0 1 (by decide) (by decide)) (And.intro (neq 0 2 (by decide) (by decide))
    (And.intro (neq 0 3 (by decide) (by decide)) (And.intro (neq 1 2 (by decide) (by decide))
    (And.intro (neq 1 3 (by decide) (by decide)) (neq 2 3 (by decide) (by decide))))))

#print axioms rectangle
#print axioms step_four
end DistanceSquare
