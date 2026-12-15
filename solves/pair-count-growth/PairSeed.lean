import PairCrossing

/-! A small checkpoint checked entirely in Lean. -/
namespace PairCount

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem checkpoint32 : Guard 31 34 := by
  have h : (List.range 35).all (fun t => decide (6 ≤ t → 8 ≤ pairs t (history 31))) = true := by
    decide +kernel
  intro t ht hb
  exact of_decide_eq_true (List.all_eq_true.mp h t (List.mem_range.mpr (by omega))) ht

theorem boundary32 : pairs 35 (history 31) = 6 := by decide +kernel

theorem seed32 : 10 ≤ a 32 := by decide +kernel

theorem small : ∀ i, i ≤ 31 → a i ≠ 5 ∧ a i ≠ 9 := by
  have h : (List.range 32).all (fun i => decide (a i ≠ 5 ∧ a i ≠ 9)) = true := by
    decide +kernel
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

theorem criterion (p b : ℕ → ℕ) (init : p 0 = 31)
    (inc : ∀ k, p k < p (k+1)) (holds : ∀ k, Guard (p k) (b k))
    (cap : ∀ k j, p k < j → j ≤ p (k+1) → a j ≤ b k) :
    ∀ m, a m ≠ 5 ∧ a m ≠ 9 := by
  intro m
  by_cases h : m ≤ 31
  · exact small m h
  have seed : 10 ≤ a (p 0 + 1) := by rw [init]; exact seed32
  have := checkpoints p b (by omega) inc seed holds cap m (by omega)
  omega

#print axioms criterion
#print axioms checkpoint32
#print axioms boundary32

end PairCount
