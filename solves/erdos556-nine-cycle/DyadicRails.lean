import Mathlib

/-! Bounds for the two increasing arithmetic progressions used in
    the odd interval cycle and the palette pigeonhole step. -/
namespace DyadicRails
theorem collision {k : ℕ} (c : Fin (k+1) → Fin k) :
    ∃ i j, i < j ∧ c i = c j := by
  obtain ⟨i,j,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  rcases lt_or_gt_of_ne ne with e|e
  · exact ⟨i,j,e,h⟩
  · exact ⟨j,i,e,h.symm⟩

theorem ratio {i j k : ℕ} (h : i < j) (q : j ≤ k) :
    ∃ d : ℕ, 2^i*d=2^j ∧ 2 ≤ d ∧ Even d ∧ d ≤ 2^k := by
  let n := j-i-1
  have r : j-i = n+1 := by unfold n; omega
  refine ⟨2^(j-i),by rw [← pow_add,Nat.add_sub_of_le h.le],?_,?_,?_⟩
  · simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ j-i by omega)
  · rw [r,pow_succ]
    exact ⟨2^n, by ring⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fit {d b s h M : ℕ} (hd : 2 ≤ d) (hb : b ≤ 2*M)
    (length : d+2*h=2*s) : b*(h+1) ≤ M*(2*s) := by
  calc
    _ ≤ (2*M)*(h+1) := Nat.mul_le_mul_right _ hb
    _ = M*(2*(h+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem disjoint (d i j : ℕ) (h : 2 ≤ d) :
    (i+1)*d-1 ≠ (j+1)*d := by
  by_cases w : i ≤ j
  · have := Nat.mul_le_mul_right d (show i+1 ≤ j+1 by omega)
    have := Nat.le_mul_of_pos_left d (show 0 < i+1 by omega)
    omega
  · have := Nat.mul_le_mul_right d (show j+1+1 ≤ i+1 by omega)
    rw [Nat.succ_mul] at this
    omega

#print axioms collision
#print axioms ratio
#print axioms fit
#print axioms disjoint
end DyadicRails
