import TwoCounts

namespace OMA.Lozenge.Attainable

open Finset

set_option maxHeartbeats 1200000

private def stencil31 : Finset ℕ := {0,1,3,4,27,28,30,31}

private theorem stencil31_subset : stencil31 ⊆ range 32 := by decide

private theorem weight31_out (s : ℕ) (hs : s ∈ range 32) (h : s ∉ stencil31) :
    weight 31 s = 0 := by
  rw [mem_range] at hs
  interval_cases s <;>
    first
    | exact False.elim (h (by decide))
    | unfold weight
      rw [Nat.choose_eq_descFactorial_div_factorial]
      decide

theorem odd_diff_mod
    (h7 : Fintype.card (OrbitSet 7 5) = 1326)
    (h8 : Fintype.card (OrbitSet 8 5) = 15271)
    (h10 : Fintype.card (OrbitSet 10 5) = 421352)
    (h11 : Fintype.card (OrbitSet 11 5) = 1482656)
    (h34 : Fintype.card (OrbitSet 34 5) = 420273319904)
    (h35 : Fintype.card (OrbitSet 35 5) = 567161428462)
    (h37 : Fintype.card (OrbitSet 37 5) = 1006285011686)
    (h38 : Fintype.card (OrbitSet 38 5) = 1324313756186) :
    (difference 15 31 38 : ZMod 3) = 2 := by
  rw [difference_mod]
  have h := sum_subset stencil31_subset
    (f := fun s => weight 31 s * (Fintype.card (OrbitSet (38-s) 5) : ZMod 3)) (by
      intro s hs ho
      rw [weight31_out s hs ho, zero_mul])
  rw [← h]
  simp only [stencil31, sum_insert, mem_insert, mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
    or_self, sum_singleton, Nat.reduceSub]
  rw [h7, h8, h10, h11, h34, h35, h37, h38]
  unfold weight
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide


theorem odd_of_counts
    (h8 : Fintype.card (OrbitSet 8 5) = 15271)
    (h11 : Fintype.card (OrbitSet 11 5) = 1482656)
    (h34 : Fintype.card (OrbitSet 34 5) = 420273319904)
    (h35 : Fintype.card (OrbitSet 35 5) = 567161428462)
    (h37 : Fintype.card (OrbitSet 37 5) = 1006285011686)
    (h38 : Fintype.card (OrbitSet 38 5) = 1324313756186) :
    NominalDomain 15 31 38 ∧
    (∀ s ≤ 31, Nonempty (Matching (38 - s) 15)) ∧
    (difference 15 31 38 : ZMod 3) = 2 ∧
    difference 15 31 38 ≠ 0 := by
  have hv := odd_diff_mod Side7.checked h8 Side10.checked h11 h34 h35 h37 h38
  refine ⟨?_, ?_, hv, ?_⟩
  · intro s hs
    interval_cases s <;> decide
  · intro s hs
    exact attainable_tile_count (by omega)
  · intro hz
    rw [hz] at hv
    exact (show ((0 : ℤ) : ZMod 3) ≠ 2 by decide) hv

#print axioms odd_of_counts

end OMA.Lozenge.Attainable
